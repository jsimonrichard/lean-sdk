from pathlib import Path
import subprocess


class SdkBinManager:
    def __init__(self):
        self.sdk_root = Path(__file__).parent / "LeanSDK"

    def build(self):
        try:
            subprocess.run(["lake", "build"], cwd=self.sdk_root, check=True)
        except subprocess.CalledProcessError as e:
            raise RuntimeError(f"Failed to build LeanSDK: {e.stdout} {e.stderr}") from e

    def get_bin_path(self):
        bin_path = self.sdk_root / ".lake" / "build" / "bin" / "lean-sdk"
        if not bin_path.exists():
            self.build()
        return bin_path
