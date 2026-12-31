"""Run the proof checks in a fresh project with only the package cache shared.

Usage: python3 audit/cold.py
Requires the package checkouts and mathlib cache for the pinned Lake manifest.
Does not change the recorded audit logs or the original project's object files.
"""
from pathlib import Path
from shutil import copy2, copytree
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent.parent
packages = (root / ".lake/packages").resolve(strict=True)
with TemporaryDirectory(prefix="matrix-completion-") as directory:
    clean = Path(directory)
    for name in ("Fast.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        copy2(root / name, clean / name)
    for subdir in ("Fast", "audit"):
        copytree(root / subdir, clean / subdir)
    (clean / ".lake").mkdir()
    (clean / ".lake/packages").symlink_to(packages, target_is_directory=True)
    run(["sh", "audit/check.sh"], cwd=clean, check=True)
