#!/usr/bin/env python3
"""Test script to run diagnostics on a LeanSDK session."""

import asyncio
import sys
from pathlib import Path
from rich import print as rprint

# Add parent directory to path to import lean_sdk
sys.path.insert(0, str(Path(__file__).parent.parent))

from lean_sdk import LeanSessionAsync, LeanRpcClientAsync


async def main():
    lean_project_path = Path("../../../test/MathlibTest").resolve()

    print(f"Creating client for project: {lean_project_path}")
    try:
        client = await asyncio.wait_for(
            LeanRpcClientAsync.create(lean_project_path), timeout=30.0
        )
    except asyncio.TimeoutError:
        print("ERROR: Client creation timed out (likely lake command hanging)")
        return

    print("\n--- Diagnostics before import ---")
    diag = await client.get_diagnostics()
    print(f"searchPath: {len(diag.searchPath)} paths")
    print(f"numCommandStates: {diag.numCommandStates}")
    print(f"hasEnvironment: {diag.hasEnvironment}")
    print(f"numImports: {diag.numImports}")
    print(f"numModules: {diag.numModules}")
    print(f"numAllModules: {diag.numAllModules}")
    print(f"imports: {diag.imports}")
    print(
        f"modules: {diag.modules[:10] if len(diag.modules) > 10 else diag.modules}"
    )  # First 10

    print("\n--- Creating session with Mathlib import ---")
    try:
        session = await LeanSessionAsync.create(client, imports=["Mathlib"])
        print("Session created successfully")

        # Also check what messages came from the import
        print(f"Session env after import: {session.env}")
    except Exception as e:
        print(f"ERROR creating session: {e}")
        import traceback

        traceback.print_exc()
        return

    # Try a more specific import
    print("\n--- Testing with more specific import: Mathlib.Topology.Basic ---")
    try:
        session2 = await LeanSessionAsync.create(
            client, imports=["Mathlib.Topology.Basic"]
        )
        diag2 = await client.get_diagnostics()
        print(f"After Mathlib.Topology.Basic import:")
        print(f"  numImports: {diag2.numImports}")
        print(f"  numAllModules: {diag2.numAllModules}")
        print(f"  imports: {diag2.imports}")
        print(f"  modules (first 10): {diag2.modules[:10]}")
    except Exception as e:
        print(f"ERROR with Mathlib.Topology.Basic: {e}")

    session = session2 if "session2" in locals() else session

    print("\n--- Diagnostics after import ---")
    diag = await client.get_diagnostics()
    print(f"searchPath: {len(diag.searchPath)} paths")
    print(f"numCommandStates: {diag.numCommandStates}")
    print(f"hasEnvironment: {diag.hasEnvironment}")
    print(f"numImports: {diag.numImports}")
    print(f"numModules: {diag.numModules}")
    print(f"numAllModules: {diag.numAllModules}")
    print(f"hasTopologyNamespace: {diag.hasTopologyNamespace}")
    print(f"imports: {diag.imports}")
    print(
        f"modules (first 20): {diag.modules[:20] if len(diag.modules) > 20 else diag.modules}"
    )
    print(f"lastEnvHash: {diag.lastEnvHash}")

    print("\n--- Trying 'open Topology' ---")
    res = await session.run_command("open Topology")
    print(
        f"Result: messages={len(res.messages)}, sorries={len(res.sorries)}, env={res.env}"
    )
    if res.messages:
        for msg in res.messages:
            print(f"  {msg.severity}: {msg.data}")

    print("\n--- Diagnostics after 'open Topology' ---")
    diag = await client.get_diagnostics()
    print(f"numCommandStates: {diag.numCommandStates}")
    print(f"numImports: {diag.numImports}")
    print(f"numAllModules: {diag.numAllModules}")

    print("\n--- Full diagnostics dump ---")
    rprint(diag)


if __name__ == "__main__":
    asyncio.run(main())
