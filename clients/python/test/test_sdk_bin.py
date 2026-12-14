"""`LEAN_SDK_BIN` names a prebuilt server binary, which must exist."""

import pytest

from lean_sdk.sdk_bin_manager import BIN_ENV_VAR, SdkBinManager


def test_override_is_used(monkeypatch, tmp_path):
    binary = tmp_path / "lean-sdk"
    binary.write_bytes(b"")
    monkeypatch.setenv(BIN_ENV_VAR, str(binary))
    assert SdkBinManager().get_bin_path() == binary


@pytest.mark.parametrize("name", ["missing", "."])
def test_override_must_be_an_existing_file(monkeypatch, tmp_path, name):
    monkeypatch.setenv(BIN_ENV_VAR, str(tmp_path / name))
    with pytest.raises(RuntimeError, match=f"{BIN_ENV_VAR}=.* is not an existing file"):
        SdkBinManager().get_bin_path()
