#!/usr/bin/env bash
# Build lean-sdk and run upstream repl's test suites through its JSON-RPC server.
#   ./test.sh            core suite (test/*.in), README examples and the Mathlib suite (test/Mathlib)
#   ./test.sh --core     core suite only
set -euo pipefail
cd "$(dirname "$0")"

(cd LeanSDK && lake build)
python3 test/run_jsonrpc_tests.py
python3 test/readme_examples.py

if [[ "${1:-}" != "--core" ]]; then
  (cd test/Mathlib && lake exe cache get > /dev/null && lake build Mathlib)
  python3 test/run_jsonrpc_tests.py --project test/Mathlib
fi
