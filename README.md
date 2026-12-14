# LEAN SDK

A JSON-RPC server for Lean `v4.36.0`, built on the Lean
[REPL](https://github.com/leanprover-community/repl) (`v4.36.0`), plus Python clients.

- `LeanSDK/` is a Lake package. It depends on upstream `REPL` for everything except the
  command handlers (`LeanSDK/Commands.lean`, vendored from upstream `REPL/Main.lean` so that
  lean-sdk can extend them), the frontend entry point (`LeanSDK/Frontend.lean`) and the
  server (`LeanSDK/Main.lean`).
- The server speaks JSON-RPC 2.0 on stdin/stdout with LSP's `Content-Length` framing. Each
  method takes an upstream REPL input as `params` and returns what upstream REPL would print
  as `result`; see the table in `LeanSDK/Main.lean`. The REPL documentation below describes
  those inputs and outputs.
- `clients/python/` holds the Python clients.

Build with `cd LeanSDK && lake build` (binary: `LeanSDK/.lake/build/bin/lean-sdk`). Run it
under `lake env` in your own project so it can find that project's imports.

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
- A failed import is reported (upstream drops the header's messages).
- The Lean sysroot is resolved once per process, not per command (~0.5 s saved per command).

Holes are plain Lean: write `(by trace_state; sorry)`. The goal comes back as an info
message, the `sorry` as a proof state that tactic mode can fill.

## Python

```python
from lean_sdk import LeanPool

async with LeanPool("path/to/lake/project", size=8, default_timeout=30) as pool:
    async with pool.session(header="import Foo") as s:
        b1 = await s.run(code, axioms=True)          # Block: .response, .status, .proof_states
        b2 = await s.run(code2, parent=b1)           # branches: several blocks may share a parent
        step = await s.apply_tactic(b1.proof_states[0], "simp")
```

Processes are warmed per header. A session keeps one process; closing it deletes its envs.
A request past its deadline (timeout + `grace_s`) gets the process killed; the session is then
replayed on a fresh process, and replayed responses must match the recorded ones.
`LeanRpcClientAsync` / `LeanSessionAsync` drive one process directly; `LeanRpcClient` /
`LeanSession` are synchronous wrappers of those.

Benchmark a project and header: `cd clients/python && uv run python -m lean_sdk.bench
--project path/to/lake/project --header "import Foo"`.

## Tests

- `./test.sh` runs upstream REPL's test suites (`test/*.in`, and `test/Mathlib`) through the
  JSON-RPC server with `test/run_jsonrpc_tests.py`; `./test.sh --core` skips Mathlib.
- `cd clients/python && uv run pytest`: the Python tests, using the `test/Mathlib` project
  (build it first; `./test.sh` does).
- `test/memory_test.py` checks that deleting envs and proof states keeps the server's memory
  flat (`--no-delete` shows the growth without them).
- `clients/python/test/stress.py` runs 1000 sessions over a pool of 8, with runaway `#eval`s.

# A read-eval-print-loop for Lean 4

Run using `lake exe repl`.
Communicates via JSON on stdin and stdout.
Commands should be separated by blank lines.

The REPL works both in "command" mode and "tactic" mode.

## Command mode

In command mode, you send complete commands (e.g. declarations) to the REPL.

Commands may be of the form

```json
{ "cmd" : "def f := 2" }
```

```json
{ "cmd" : "example : f = 2 := rfl", "env" : 1 }
```

The `env` field, if present,
must contain a number received in the `env` field of a previous response,
and causes the command to be run in the existing environment.

If there is no `env` field, a new environment is created.

You can only use `import` commands when you do not specify the `env` field.

You can backtrack simply by using earlier values for `env`.

The response includes:
* A numeric label for the `Environment` after your command,
  which you can use as the starting point for subsequent commands.
* Any messages generated while processing your command.
* A list of the `sorry`s in your command, including
  * their expected type, and
  * a numeric label for the proof state at the `sorry`, which you can then use in tactic mode.

Example output:

```json
{"sorries":
 [{"pos": {"line": 1, "column": 18},
   "endPos": {"line": 1, "column": 23},
   "goal": "⊢ Nat",
   "proofState": 0}],
 "messages":
 [{"severity": "error",
   "pos": {"line": 1, "column": 23},
   "endPos": {"line": 1, "column": 26},
   "data":
   "type mismatch\n  rfl\nhas type\n  f = f : Prop\nbut is expected to have type\n  f = 2 : Prop"}],
 "env": 6}
```

showing any messages generated, and sorries with their goal states.

## File mode

There is a simple wrapper around command mode that allows reading in an entire file.

If `test/file.lean` contains
```lean
def f : Nat := 37

def g := 2

theorem h : f + g = 39 := by exact rfl
```

then
```
echo '{"path": "test/file.lean", "allTactics": true}' | lake exe repl
```
results in output
```json
{"tactics":
 [{"tactic": "exact rfl",
   "proofState": 0,
   "pos": {"line": 5, "column": 29},
   "goals": "⊢ f + g = 39",
   "endPos": {"line": 5, "column": 38}}],
 "env": 0}
 ```

## Tactic mode (experimental)

To enter tactic mode issue a command containing a `sorry`,
and then use the `proofState` index returned for each `sorry`.

Example usage:
```json
{"cmd" : "def f (x : Unit) : Nat := by sorry"}

{"sorries":
 [{"proofState": 0,
   "pos": {"line": 1, "column": 29},
   "goal": "x : Unit\n⊢ Nat",
   "endPos": {"line": 1, "column": 34}}],
 "messages":
 [{"severity": "warning",
   "pos": {"line": 1, "column": 4},
   "endPos": {"line": 1, "column": 5},
   "data": "declaration uses 'sorry'"}],
 "env": 0}

{"tactic": "apply Int.natAbs", "proofState": 0}

{"proofState": 1, "goals": ["x : Unit\n⊢ Int"]}

{"tactic": "exact -37", "proofState": 1}

{"proofState": 2, "goals": []}
```

You can use `sorry` in tactic mode.
The result will contain additional `proofState` identifiers for the goal at each sorry.

At present there is nothing you can do with a completed proof state:
we would like to extend this so that you can replace the original `sorry` with your tactic script,
and obtain the resulting `Environment`

## Pickling

The REPL supports pickling environments and proof states to disk as `.olean` files.
As long as the same imports are available, it should be possible to move such an `.olean` file
to another machine and unpickle into a new REPL session.

The commands are

```json
{"pickleTo": "path/to/file.olean", "env": 7}

{"pickleTo": "path/to/file.olean", "proofState": 17}

{"unpickleEnvFrom": "path/to/file.olean"}

{"unpickleProofStateFrom": "path/to/file.olean"}
```

The unpickling commands will report the new "env" or "proofState" identifier that
you can use in subsequent commands.

Pickling is quite efficient:
* we don't record full `Environment`s, only the changes relative to imports
* unpickling uses memory mapping
* file sizes are generally small, but see https://github.com/digama0/leangz if compression is
  desirable

## Using the REPL from another project

Set up your project as usual using `lake new` or `lake init`
(or the interactive setup GUI available via the VSCode extension under the `∀` menu).

In that project, add `require` statements in the `lakefile.lean` for any dependencies you need
(e.g. Mathlib). (You probably should verify that `lake build` works as expected in that project.)

Now you can run the REPL as:
```shell
lake env ../path/to/repl/.lake/build/bin/repl < commands.in
```
(Here `../path/to/repl/` represents the path to your checkout of this repository,
in which you've already run `lake build`.)

The `lake env` prefix sets up the environment associated to your local project, so that the REPL
can find needed imports.

## Future work

* Replay tactic scripts from tactic mode back into the original `sorry`.
* Currently if you create scoped environment extensions (e.g. scoped notations) in a session
  these are not correctly pickled and unpickled in later sessions.
