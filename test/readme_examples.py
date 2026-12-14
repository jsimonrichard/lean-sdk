#!/usr/bin/env python3
"""Check that the README's JSON-RPC examples are what the server answers.

Every ```jsonrpc block in README.md (indented or not) holds requests (`--> {...}`) and the
responses they get (`<-- {...}`); a JSON value may span several lines. All blocks run in order through one
server started from the repository root, so a block can use the envs and proof states of
the blocks before it. A response must equal the one written, except that the string "…"
in the written response matches any value (for machine-specific fields).

Usage: test/readme_examples.py [--bin PATH]. Standard library only.
"""

import argparse
import json
import re
import subprocess
import sys
import textwrap
from pathlib import Path

from run_jsonrpc_tests import DEFAULT_BIN, ROOT, TIMEOUT_S, lake_env_sysroot, parse_responses

BLOCK = re.compile(r"^[ \t]*```jsonrpc\n(.*?)^[ \t]*```", re.MULTILINE | re.DOTALL)
MARKER = re.compile(r"^(-->|<--) ", re.MULTILINE)
ANY = "…"


def read_examples(text: str) -> tuple[list[dict], list[dict]]:
    """The requests and the written responses, in README order."""
    requests, responses = [], []
    for block in BLOCK.findall(text):
        block = textwrap.dedent(block)  # blocks may be indented in list items
        parts = MARKER.split(block)
        if parts[0].strip():
            raise ValueError(f"text before the first --> or <-- in block:\n{block}")
        for arrow, body in zip(parts[1::2], parts[2::2]):
            (requests if arrow == "-->" else responses).append(json.loads(body))
    return requests, responses


def matches(got, want) -> bool:
    if want == ANY:
        return True
    if isinstance(want, dict):
        return (
            isinstance(got, dict)
            and got.keys() == want.keys()
            and all(matches(got[k], want[k]) for k in want)
        )
    if isinstance(want, list):
        return (
            isinstance(got, list)
            and len(got) == len(want)
            and all(matches(g, w) for g, w in zip(got, want))
        )
    return got == want


def frame(msg: dict) -> bytes:
    body = json.dumps(msg).encode()
    return b"Content-Length: %d\r\n\r\n" % len(body) + body


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN)
    args = parser.parse_args()

    requests, written = read_examples((ROOT / "README.md").read_text())
    expected = {r["id"]: r for r in written}
    if len(expected) != len(written):
        print("README: two written responses share an id")
        return 1
    stdin = b"".join(frame(r) for r in requests)
    proc = subprocess.run(
        [str(args.bin.resolve())], input=stdin, capture_output=True, cwd=ROOT,
        env=lake_env_sysroot(), timeout=TIMEOUT_S,
    )
    if proc.returncode != 0:
        print(f"server exit code {proc.returncode}; stderr:\n{proc.stderr.decode()}")
        return 1
    got = {r["id"]: r for r in parse_responses(proc.stdout)}
    failures = 0
    for req in requests:
        if "id" not in req:
            continue  # a notification: no response
        rid = req["id"]
        if rid not in expected:
            print(f"README: request {rid} ({req['method']}) has no written response")
            failures += 1
        elif not matches(got.get(rid), expected[rid]):
            print(
                f"request {rid} ({req['method']}):\n"
                f"  got:     {json.dumps(got.get(rid), ensure_ascii=False)}\n"
                f"  written: {json.dumps(expected[rid], ensure_ascii=False)}"
            )
            failures += 1
    unanswered = expected.keys() - {r.get("id") for r in requests}
    for rid in sorted(unanswered):
        print(f"README: written response {rid} has no request")
        failures += 1
    total = sum("id" in r for r in requests)
    print(f"README examples: {total - failures}/{total} match")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
