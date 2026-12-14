#!/usr/bin/env python3
"""Check that deleting envs and proof states keeps lean-sdk's memory flat.

Builds a header env once, then repeats N times: extend it with 5 chained commands (each
also records one proof state, from a `sorry`), then delete those 5 envs and proof states.
Prints the server's resident memory (VmRSS) as it goes. With --no-delete, skips the deletes,
to show the growth that deleting prevents.

Usage: test/memory_test.py [--iterations N] [--no-delete] [--bin PATH] [--max-growth-mib M]
Exits non-zero if --max-growth-mib is given and RSS grew by more than that between the
first sample (after warm-up) and the last. Linux only (reads /proc). Standard library only.
"""

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

from run_jsonrpc_tests import lake_env_sysroot

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BIN = ROOT / "LeanSDK" / ".lake" / "build" / "bin" / "lean-sdk"
HEADER = "def base : Nat := 1"
CHAIN = 5


class Server:
    def __init__(self, binary: Path):
        self.proc = subprocess.Popen(
            [str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=ROOT,
            env=lake_env_sysroot(),
        )
        self.next_id = 0

    def call(self, method: str, params: dict | None = None) -> dict:
        self.next_id += 1
        msg = {"jsonrpc": "2.0", "id": self.next_id, "method": method}
        if params is not None:
            msg["params"] = params
        body = json.dumps(msg).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.proc.stdin.flush()
        header = self.proc.stdout.readline()
        assert header.startswith(b"Content-Length: "), header
        length = int(header.removeprefix(b"Content-Length: "))
        assert self.proc.stdout.readline() == b"\r\n"
        resp = json.loads(self.proc.stdout.read(length))
        assert resp.get("id") == self.next_id and "result" in resp, resp
        assert "message" not in resp["result"], resp
        return resp["result"]

    def rss_mib(self) -> float:
        for line in Path(f"/proc/{self.proc.pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) / 1024
        raise RuntimeError("no VmRSS in /proc status")

    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait(timeout=30) == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--iterations", type=int, default=10_000)
    parser.add_argument("--no-delete", action="store_true")
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN)
    parser.add_argument("--max-growth-mib", type=float, default=None)
    parser.add_argument("--warmup", type=int, default=200)
    args = parser.parse_args()

    server = Server(args.bin)
    header_env = server.call("runCommand", {"cmd": HEADER})["env"]
    samples_every = max(1, args.iterations // 10)
    start, baseline = time.monotonic(), None
    print(f"{'iteration':>9} {'rss_mib':>8} {'envs':>6} {'proofStates':>11}")
    for i in range(1, args.iterations + 1):
        env, envs, proof_states = header_env, [], []
        for j in range(CHAIN):
            cmd = f"theorem t{j} : base + {j} = {j} + 1 := by omega\n"
            cmd += f"example : base = {j} + 1 := by sorry"
            res = server.call("runCommand", {"cmd": cmd, "env": env})
            env = res["env"]
            envs.append(env)
            proof_states += [s["proofState"] for s in res.get("sorries", [])]
        if not args.no_delete:
            for e in envs:
                server.call("deleteEnv", {"env": e})
            for p in proof_states:
                server.call("deleteProofState", {"proofState": p})
        if i == args.warmup:
            baseline = server.rss_mib()
        if i % samples_every == 0 or i == args.iterations:
            diag = server.call("getDiagnostics")
            print(f"{i:>9} {server.rss_mib():>8.1f} {diag['numCommandStates']:>6} "
                  f"{diag['numProofStates']:>11}", flush=True)
    final = server.rss_mib()
    elapsed = time.monotonic() - start
    server.close()
    commands = args.iterations * CHAIN
    print(f"{commands} commands in {elapsed:.1f}s ({commands / elapsed:.0f}/s)")
    if baseline is None:
        print("too few iterations for a post-warm-up baseline")
        return 0
    growth = final - baseline
    print(f"rss after warm-up ({args.warmup} it.): {baseline:.1f} MiB; final: {final:.1f} MiB; "
          f"growth: {growth:+.1f} MiB")
    if args.max_growth_mib is not None and growth > args.max_growth_mib:
        print(f"FAILED: growth exceeds {args.max_growth_mib} MiB")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
