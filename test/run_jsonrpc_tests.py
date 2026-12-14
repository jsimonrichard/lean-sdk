#!/usr/bin/env python3
"""Run upstream `repl`'s test suite (test/*.in) through lean-sdk's JSON-RPC server.

Each `.in` file holds upstream `repl` inputs separated by blank lines. Every input is sent
as a JSON-RPC request whose method is chosen from the input's shape, exactly as upstream's
`parse` chooses a handler. The `result` of each response must equal the corresponding JSON
value in the `.expected.out` file (compared as JSON, not as text), once the messages' `kind`
is dropped: lean-sdk adds it (`LeanSDK.Message`) and upstream's fixtures predate it.

Usage:
  test/run_jsonrpc_tests.py [--bin PATH] [--project DIR] [test-name ...]

Without --project, runs test/*.in from the repository root (the fixtures refer to files as
`test/...`), with LEAN_SYSROOT from LeanSDK's `lake env` (see `lake_env_sysroot`). With --project DIR (e.g. test/Mathlib), runs DIR/test/*.in from DIR under
`lake env`, like upstream's Mathlib test script; build DIR first (`lake exe cache get &&
lake build Mathlib`). Standard library only.
"""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BIN = ROOT / "LeanSDK" / ".lake" / "build" / "bin" / "lean-sdk"
TIMEOUT_S = 300


def lake_env_sysroot() -> dict[str, str]:
    """The environment for running the bare binary outside a Lake project directory.

    Without LEAN_SYSROOT, the server asks `lean --print-prefix`, which the elan proxy
    resolves from the current directory: at the repository root (no lean-toolchain) that
    is elan's default toolchain, or an error where there is none (as in CI). Take the
    sysroot from LeanSDK's own `lake env` instead, so it is the toolchain the binary was
    built with. Raises CalledProcessError if `lake env` fails.
    """
    sysroot = subprocess.run(
        ["lake", "env", "printenv", "LEAN_SYSROOT"],
        cwd=ROOT / "LeanSDK", capture_output=True, text=True, check=True,
    ).stdout.strip()
    if not sysroot:
        raise RuntimeError("`lake env` in LeanSDK/ set no LEAN_SYSROOT")
    return {**os.environ, "LEAN_SYSROOT": sysroot}


def method_for(params: dict) -> str:
    """Mirror the order of upstream `REPL/Main.lean`'s `parse`."""
    if "tactic" in params and "proofState" in params:
        return "runProofStep"
    if "pickleTo" in params and "env" in params:
        return "pickleEnvironment"
    if "unpickleEnvFrom" in params:
        return "unpickleEnvironment"
    if "pickleTo" in params and "proofState" in params:
        return "pickleProofState"
    if "unpickleProofStateFrom" in params:
        return "unpickleProofState"
    if "cmd" in params:
        return "runCommand"
    if "path" in params:
        return "processFile"
    raise ValueError(f"cannot map input to a method: {params}")


def read_inputs(path: Path) -> list[dict]:
    """Split on blank lines and skip comments, like upstream's `getLines` loop."""
    inputs, block = [], []
    for line in path.read_text().splitlines() + [""]:
        if line.strip():
            block.append(line)
            continue
        if block:
            # Upstream drops line ends when joining (`trimAsciiEnd`), and its JSON parser
            # accepts raw control characters inside strings.
            query = "".join(line.rstrip() for line in block)
            block = []
            if not (query.startswith("#") or query.startswith("--")):
                inputs.append(json.loads(query, strict=False))
    return inputs


def read_expected(path: Path) -> list:
    text, decoder, values, i = path.read_text(), json.JSONDecoder(), [], 0
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if i == len(text):
            return values
        value, i = decoder.raw_decode(text, i)
        values.append(value)


def frame(request_id: int, method: str, params: dict) -> bytes:
    body = json.dumps(
        {"jsonrpc": "2.0", "id": request_id, "method": method, "params": params},
        ensure_ascii=False,
    ).encode()
    return b"Content-Length: %d\r\n\r\n" % len(body) + body


def parse_responses(stdout: bytes) -> list[dict]:
    responses, i = [], 0
    while i < len(stdout):
        header_end = stdout.index(b"\r\n\r\n", i)
        headers = dict(
            line.split(": ", 1) for line in stdout[i:header_end].decode().split("\r\n")
        )
        start = header_end + 4
        end = start + int(headers["Content-Length"])
        responses.append(json.loads(stdout[start:end]))
        i = end
    return responses


def upstream_view(result):
    """`result` without what lean-sdk adds to upstream's messages (their `kind`)."""
    if isinstance(result, dict) and isinstance(result.get("messages"), list):
        messages = [{k: v for k, v in m.items() if k != "kind"} for m in result["messages"]]
        return {**result, "messages": messages}
    return result


def run_test(
    command: list[str], cwd: Path, env: dict[str, str] | None, test_dir: Path, name: str
) -> str | None:
    """Return None on success, or a description of the first failure."""
    inputs = read_inputs(test_dir / f"{name}.in")
    expected = read_expected(test_dir / f"{name}.expected.out")
    stdin = b"".join(frame(i, method_for(p), p) for i, p in enumerate(inputs))
    proc = subprocess.run(
        command, input=stdin, capture_output=True, cwd=cwd, env=env, timeout=TIMEOUT_S
    )
    if proc.returncode != 0:
        return f"exit code {proc.returncode}; stderr:\n{proc.stderr.decode()}"
    responses = parse_responses(proc.stdout)
    if len(responses) != len(inputs):
        return f"{len(inputs)} requests but {len(responses)} responses"
    if len(expected) != len(inputs):
        return f"{len(inputs)} requests but {len(expected)} expected outputs"
    for i, (resp, want) in enumerate(zip(responses, expected)):
        if resp.get("id") != i or "result" not in resp:
            return f"request {i}: bad response {json.dumps(resp)}"
        if upstream_view(resp["result"]) != want:
            return (
                f"request {i} ({json.dumps(inputs[i])}):\n"
                f"  got:      {json.dumps(resp['result'], ensure_ascii=False)}\n"
                f"  expected: {json.dumps(want, ensure_ascii=False)}"
            )
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN)
    parser.add_argument("--project", type=Path, default=None)
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()

    binary = args.bin.resolve()
    if not binary.exists():
        print(f"lean-sdk binary not found at {binary}; run `lake build` in LeanSDK/")
        return 2
    if args.project is None:
        cwd, command, env = ROOT, [str(binary)], lake_env_sysroot()
    else:
        cwd, command, env = args.project.resolve(), ["lake", "env", str(binary)], None
    test_dir = cwd / "test"

    def has_expected(p: Path) -> bool:
        return (test_dir / f"{p.stem}.expected.out").exists()

    inputs = sorted(test_dir.glob("*.in"))
    names = args.names or [p.stem for p in inputs if has_expected(p)]
    failures = 0
    for name in names:
        error = run_test(command, cwd, env, test_dir, name)
        print(f"{name}: {'PASSED' if error is None else 'FAILED'}")
        if error is not None:
            failures += 1
            print("  " + error.replace("\n", "\n  "))
    skipped = [p.name for p in inputs if not has_expected(p)]
    if skipped and not args.names:
        print(f"skipped (no .expected.out, as upstream): {', '.join(skipped)}")
    print(f"{len(names) - failures}/{len(names)} passed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
