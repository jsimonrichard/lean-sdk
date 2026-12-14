# LEAN SDK

A JSON-RPC server for Lean `v4.36.0`, built on the Lean
[REPL](https://github.com/leanprover-community/repl) (`v4.36.0`), plus Python clients.

- `LeanSDK/` is a Lake package. It depends on upstream `REPL` for everything except the
  command handlers (`LeanSDK/Commands.lean`, vendored from upstream `REPL/Main.lean` so that
  lean-sdk can extend them), the frontend entry point (`LeanSDK/Frontend.lean`) and the
  server (`LeanSDK/Main.lean`).
- The server speaks JSON-RPC 2.0 on stdin/stdout with LSP's `Content-Length` framing. Each
  method takes an upstream REPL input as `params` and returns what upstream REPL would print
  as `result`; [Methods](#methods) below documents them.
- `clients/python/` holds the Python clients.

Build with `cd LeanSDK && lake build` (binary: `LeanSDK/.lake/build/bin/lean-sdk`).

## What lean-sdk adds to the REPL

- `runCommand` options:
  - `axioms: true`: the result lists each constant the command added, with every axiom it
    depends on: `"axioms": [{"decl", "axioms", "line"}]`. `example`s are not kept in the
    environment, so they are not listed.
  - `timeoutMs`: cancels the command on expiry (Lean's own cancellation) and returns
    `{"timeout": true, "message", "messages"}`. Code run by `#eval` may ignore cancellation;
    then the server does not answer and the client must kill it (the Python pool does).
  - `maxHeartbeats`: for that command only.
- `deleteEnv {env}` and `deleteProofState {proofState}` free memory. Ids are never reused;
  a deleted id is an error like any unknown id.
- Messages carry Lean's `kind` (their tag, as `lean --json` reports it), so that trace
  messages (`kind: "trace"`) can be told from a command's output; see
  [Messages and output](#messages-and-output).
- A failed import is reported (upstream drops the header's messages).
- The Lean sysroot is resolved once per process, not per command (~0.5 s saved per command).

## Python

Add the client to a uv project:

```toml
[tool.uv.sources]
lean-sdk = { git = "https://github.com/jsimonrichard/lean-sdk", subdirectory = "clients/python" }
```

(and `lean-sdk` in `dependencies`); add `tag = "v4.36.0-sdk.N"` to pin a release. The
package includes the server's sources and builds the server on first use, which needs `lake`
on the `PATH` and network access once. To use a prebuilt server instead (e.g. on machines
without network access), set `LEAN_SDK_BIN` to its path; it must be an existing file, or
starting a server raises.

```python
from lean_sdk import LeanPool

async with LeanPool("path/to/lake/project", size=8, default_timeout=30) as pool:
    async with pool.session(header="import Foo") as s:
        b1 = await s.run("theorem t (n : Nat) : n + 0 = n := by sorry", axioms=True)
        b2 = await s.run("example : 1 + 0 = 1 := t 1", parent=b1)  # several blocks may share a parent
        step = await s.apply_tactic(b1.proof_states[0], "simp")
        # b1.status == "sorry", b2.status == "ok", step.response.proofStatus == "Completed"
```

Processes are warmed per header. A session keeps one process; closing it deletes its envs.
A request past its deadline (timeout + `grace_s`) gets the process killed; the session is then
replayed on a fresh process, and replayed responses must match the recorded ones.
`LeanRpcClientAsync` / `LeanSessionAsync` drive one process directly; `LeanRpcClient` /
`LeanSession` are synchronous wrappers of those.

Benchmark a project and header: `cd clients/python && uv run python -m lean_sdk.bench
--project path/to/lake/project --header "import Foo"`.

## Running lean-sdk in your project

The server finds imports through `LEAN_PATH` and the Lean library through `LEAN_SYSROOT`;
`lake env` sets both for a Lake project. Build your project (`lake build`), then either:

- run the server under `lake env` from the project's directory:
  `lake env path/to/lean-sdk/LeanSDK/.lake/build/bin/lean-sdk`; or
- use the Python client: `LeanPool(project)` and `LeanRpcClientAsync.create(project)` read the
  project's `LEAN_PATH` from `lake env` and start the server in the project's directory.

The project must use the same Lean version as lean-sdk (`v4.36.0`).

## Methods

Each request is a JSON-RPC 2.0 message framed as in LSP: a `Content-Length: <bytes>` header,
a blank line (`\r\n\r\n`), then the JSON body. Below, `-->` is a request body and `<--` the
response body; the examples run in order through one server started at the repository root
(`test/readme_examples.py` checks them), so later examples use the envs and proof states of
earlier ones.

| method                | params                                             |
|-----------------------|----------------------------------------------------|
| `runCommand`          | `{"cmd", "env"?, "allTactics"?, "rootGoals"?, "infotree"?, "axioms"?, "timeoutMs"?, "maxHeartbeats"?}` |
| `processFile`         | `{"path", "env"?, "allTactics"?, ...}`             |
| `runProofStep`        | `{"tactic", "proofState"}`                         |
| `pickleEnvironment`   | `{"pickleTo", "env"}`                              |
| `unpickleEnvironment` | `{"unpickleEnvFrom"}`                              |
| `pickleProofState`    | `{"pickleTo", "proofState"}`                       |
| `unpickleProofState`  | `{"unpickleProofStateFrom", "env"?}`               |
| `deleteEnv`           | `{"env"}`                                          |
| `deleteProofState`    | `{"proofState"}`                                   |
| `getDiagnostics`      | none                                               |

### `runCommand`: command mode

Sends complete commands (declarations, `#eval`s, ...). The result has a numeric label for the
environment after the command, which later commands can start from:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 1, "method": "runCommand", "params": {"cmd": "def f := 2"}}
<-- {"jsonrpc": "2.0", "id": 1, "result": {"env": 0}}
--> {"jsonrpc": "2.0", "id": 2, "method": "runCommand", "params": {"cmd": "example : f = 2 := rfl", "env": 0}}
<-- {"jsonrpc": "2.0", "id": 2, "result": {"env": 1}}
```

`env`, if present, must be a number from an earlier result; the command then runs in that
environment. Without `env`, a new environment is created, and only then may the command
start with `import`s. You can branch or backtrack by reusing an earlier `env`: envs are
never changed by later commands.

The result also has the messages the command produced, and the `sorry`s in it, each with its
goal and a numeric label for the proof state at the `sorry`, for use in tactic mode:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 3, "method": "runCommand",
     "params": {"cmd": "theorem t (x : Nat) : x + 0 = x := by sorry", "env": 0}}
<-- {"jsonrpc": "2.0", "id": 3, "result": {
      "env": 2,
      "messages": [{"severity": "warning", "pos": {"line": 1, "column": 8},
                    "endPos": {"line": 1, "column": 9}, "data": "declaration uses `sorry`",
                    "kind": "hasSorry"}],
      "sorries": [{"pos": {"line": 1, "column": 38}, "endPos": {"line": 1, "column": 43},
                   "goal": "x : Nat\n⊢ x + 0 = x", "proofState": 0}]}}
```

Positions are relative to `cmd`. `allTactics: true` adds every tactic with its goals and a
proof state, `rootGoals: true` the goals of each theorem, and `infotree` the info trees
(`"full"`, `"tactics"`, `"original"` or `"substantive"`), as in upstream.

lean-sdk's own options:

- `axioms: true` lists each constant the command added, with the axioms it depends on and
  its line. Here `native_decide` adds an auxiliary axiom, which `v` depends on:

  ```jsonrpc
  --> {"jsonrpc": "2.0", "id": 4, "method": "runCommand", "params": {"axioms": true, "env": 0,
       "cmd": "theorem u : f = 2 := by decide\ntheorem v : f = 2 := by native_decide"}}
  <-- {"jsonrpc": "2.0", "id": 4, "result": {"env": 3, "axioms": [
        {"decl": "u", "axioms": [], "line": 1},
        {"decl": "v", "axioms": ["v._native.native_decide.ax_1"], "line": 2},
        {"decl": "v._native.native_decide.ax_1", "axioms": ["v._native.native_decide.ax_1"], "line": 2}]}}
  ```

- `timeoutMs` cancels the command when it expires. Nothing the command recorded is kept:

  ```jsonrpc
  --> {"jsonrpc": "2.0", "id": 5, "method": "runCommand",
       "params": {"cmd": "example : True := by sleep 2000; trivial", "env": 0, "timeoutMs": 500}}
  <-- {"jsonrpc": "2.0", "id": 5, "result": {"timeout": true, "message": "Command timed out after 500 ms.", "messages": []}}
  ```

  Code run by `#eval` may ignore the cancellation; then no response comes and the client
  must kill the server.

- `maxHeartbeats` sets Lean's `maxHeartbeats` for this command alone:

  ```jsonrpc
  --> {"jsonrpc": "2.0", "id": 6, "method": "runCommand", "params": {"env": 0, "maxHeartbeats": 10,
       "cmd": "example : (List.range 200).sum = 19900 := by decide"}}
  <-- {"jsonrpc": "2.0", "id": 6, "result": {"env": 5, "messages": [{"severity": "error",
        "pos": {"line": 1, "column": 45}, "endPos": {"line": 1, "column": 51},
        "data": "(deterministic) timeout at `whnf`, maximum number of heartbeats (10) has been reached\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit.\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command.",
        "kind": "runtime.maxHeartbeats"}]}}
  ```

#### Messages and output

Each message has a `severity` (`info`, `warning` or `error`), a position range in the command
(`pos`, `endPos`), its text (`data`), and, if Lean tagged it, its `kind`: `trace` for trace
messages, `hasSorry`, a linter's name, a named error, ... (`kind` is lean-sdk's own).

What a command prints comes back as info messages. Everything one `#eval` prints, on stdout
or stderr, is a single message at that `#eval` (Lean's own capture), so `pos.line` is the
line of the `#eval` that produced it, even when the printing happens in a function it
calls. One `#eval` can produce several messages at the same position (a `dbg_trace`, then
the value); they come in the order Lean produced them. Trace messages are info messages
too, at the command or term they trace; their `kind` is `trace`, while a command's output
has no `kind`:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 7, "method": "runCommand", "params": {"env": 0,
     "cmd": "def greet (n : Nat) : IO Unit := IO.println s!\"hello {n}\"\n#eval greet f\nset_option trace.Meta.Tactic.simp.rewrite true in\nexample : 0 + 2 = 2 := by simp"}}
<-- {"jsonrpc": "2.0", "id": 7, "result": {"env": 6, "messages": [
      {"severity": "info", "pos": {"line": 2, "column": 0}, "endPos": {"line": 2, "column": 5}, "data": "hello 2"},
      {"severity": "info", "pos": {"line": 4, "column": 26}, "endPos": {"line": 4, "column": 30}, "kind": "trace",
       "data": "[Meta.Tactic.simp.rewrite] Nat.zero_add:1000:\n      0 + 2\n    ==>\n      2\n[Meta.Tactic.simp.rewrite] eq_self:1000:\n      2 = 2\n    ==>\n      True"}]}}
```

For a command without `env`, the result includes the header's messages (a failed or
deprecated import); upstream drops them, so a failed import looks like an empty, error-free
environment there.

### `runProofStep`: tactic mode

Runs a tactic on a proof state from a `sorry` (or from `allTactics`, `rootGoals` or an
earlier step). The result is a new proof state, its goals, and whether the proof is complete:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 8, "method": "runProofStep", "params": {"tactic": "induction x", "proofState": 0}}
<-- {"jsonrpc": "2.0", "id": 8, "result": {"proofState": 1,
      "goals": ["case zero\n⊢ 0 + 0 = 0", "case succ\nn✝ : Nat\na✝ : n✝ + 0 = n✝\n⊢ n✝ + 1 + 0 = n✝ + 1"],
      "proofStatus": "Incomplete: open goals remain"}}
--> {"jsonrpc": "2.0", "id": 9, "method": "runProofStep", "params": {"tactic": "all_goals simp", "proofState": 1}}
<-- {"jsonrpc": "2.0", "id": 9, "result": {"proofState": 2, "goals": [], "proofStatus": "Completed"}}
```

A `sorry` in the tactic adds `sorries` with further proof states. A proof state from a
command's `sorry` uses the environment from before that command, so a tactic cannot use
constants declared earlier in the same command; declare them in a parent command.

### `processFile`: file mode

Runs a whole file, relative to the server's working directory, as one command:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 10, "method": "processFile", "params": {"path": "test/file.lean", "allTactics": true}}
<-- {"jsonrpc": "2.0", "id": 10, "result": {"env": 7, "tactics": [{"tactic": "exact rfl", "proofState": 3,
      "pos": {"line": 5, "column": 29}, "endPos": {"line": 5, "column": 38}, "goals": "⊢ f + g = 39",
      "usedConstants": ["f", "g", "instHAdd", "HAdd.hAdd", "Nat", "instAddNat", "rfl"]}]}}
```

### Pickling

Environments and proof states can be saved to `.olean` files and loaded into a server that
has the same imports available:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 11, "method": "pickleEnvironment", "params": {"pickleTo": "/tmp/lean-sdk-env.olean", "env": 0}}
<-- {"jsonrpc": "2.0", "id": 11, "result": {"env": 0}}
--> {"jsonrpc": "2.0", "id": 12, "method": "unpickleEnvironment", "params": {"unpickleEnvFrom": "/tmp/lean-sdk-env.olean"}}
<-- {"jsonrpc": "2.0", "id": 12, "result": {"env": 8}}
--> {"jsonrpc": "2.0", "id": 13, "method": "pickleProofState", "params": {"pickleTo": "/tmp/lean-sdk-ps.olean", "proofState": 0}}
<-- {"jsonrpc": "2.0", "id": 13, "result": {"proofState": 4, "goals": ["x : Nat\n⊢ x + 0 = x"],
      "proofStatus": "Incomplete: open goals remain"}}
--> {"jsonrpc": "2.0", "id": 14, "method": "unpickleProofState", "params": {"unpickleProofStateFrom": "/tmp/lean-sdk-ps.olean"}}
<-- {"jsonrpc": "2.0", "id": 14, "result": {"proofState": 5, "goals": ["x : Nat\n⊢ x + 0 = x"],
      "proofStatus": "Incomplete: open goals remain"}}
```

Only the changes relative to the imports are stored, and unpickling memory-maps the file.
Scoped environment extensions (e.g. scoped notations) created in a session are not pickled
correctly (an upstream limit). The Python pool does not replay pickling, so a session that
pickles cannot be recovered after its process dies.

### `deleteEnv`, `deleteProofState`

Free an env or a proof state. The result echoes the params; the id is then unknown, like
any id never issued (ids are never reused). Deleting an env does not delete the proof states
recorded from it.

```jsonrpc
--> {"jsonrpc": "2.0", "id": 15, "method": "deleteEnv", "params": {"env": 1}}
<-- {"jsonrpc": "2.0", "id": 15, "result": {"env": 1}}
--> {"jsonrpc": "2.0", "id": 16, "method": "runCommand", "params": {"cmd": "#eval f", "env": 1}}
<-- {"jsonrpc": "2.0", "id": 16, "result": {"message": "Unknown environment."}}
--> {"jsonrpc": "2.0", "id": 17, "method": "deleteProofState", "params": {"proofState": 2}}
<-- {"jsonrpc": "2.0", "id": 17, "result": {"proofState": 2}}
```

### `getDiagnostics`

The server's search path and sysroot, and how many envs and proof states it holds:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 18, "method": "getDiagnostics"}
<-- {"jsonrpc": "2.0", "id": 18, "result": {"numCommandStates": 7, "numProofStates": 5, "searchPath": "…", "sysroot": "…"}}
```

### Errors

A failure the REPL reports (an unknown `env`, a Lean error in tactic mode) is a `result`
with upstream's `{"message": ...}` object, as in the `deleteEnv` example. A malformed request
(unknown method, missing or ill-typed `params`, a bad header) gets a JSON-RPC `error`:

```jsonrpc
--> {"jsonrpc": "2.0", "id": 19, "method": "frobnicate", "params": {}}
<-- {"jsonrpc": "2.0", "id": 19, "error": {"code": -32601, "message": "Unknown method: frobnicate"}}
```

## Tests

- `./test.sh` runs upstream REPL's test suites (`test/*.in`, and `test/Mathlib`) through the
  JSON-RPC server with `test/run_jsonrpc_tests.py`, and checks this README's examples with
  `test/readme_examples.py`; `./test.sh --core` skips Mathlib.
- `cd clients/python && uv run pytest`: the Python tests, using the `test/Mathlib` project
  (build it first; `./test.sh` does).
- `test/memory_test.py` checks that deleting envs and proof states keeps the server's memory
  flat (`--no-delete` shows the growth without them).
- `clients/python/test/stress.py` runs 1000 sessions over a pool of 8, with runaway `#eval`s.

Planned work is in [TODO.md](TODO.md).
