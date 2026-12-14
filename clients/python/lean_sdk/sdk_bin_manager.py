import os
from pathlib import Path
import subprocess

BIN_ENV_VAR = "LEAN_SDK_BIN"


class SdkBinManager:
    """Finds the lean-sdk server binary.

    If `LEAN_SDK_BIN` is set, it names a prebuilt binary, which must be an existing file:
    nothing is built (for machines without network access). Otherwise the binary is built
    from the package's bundled `LeanSDK/` sources on first use, which needs `lake` and
    network access once.
    """

    def __init__(self):
        self.sdk_root = Path(__file__).parent / "LeanSDK"

    def build(self):
        try:
            subprocess.run(["lake", "build"], cwd=self.sdk_root, check=True)
        except subprocess.CalledProcessError as e:
            raise RuntimeError(f"Failed to build LeanSDK: {e.stdout} {e.stderr}") from e

    def get_bin_path(self) -> Path:
        override = os.environ.get(BIN_ENV_VAR)
        if override is not None:
            bin_path = Path(override)
            if not bin_path.is_file():
                raise RuntimeError(f"{BIN_ENV_VAR}={override!r} is not an existing file")
            return bin_path
        bin_path = self.sdk_root / ".lake" / "build" / "bin" / "lean-sdk"
        if not bin_path.exists():
            self.build()
        return bin_path
