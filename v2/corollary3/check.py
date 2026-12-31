"""Compile the comparison using the two adjacent Lean projects, then replay it."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SAMPLING = HERE.parent / "sampling"
NONCONVEX = HERE.parent / "nonconvex"


def run(args, cwd=HERE, env=None, capture=False):
    return subprocess.run(args, cwd=cwd, env=env, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def prepare(directory):
    # Never rewrite either source tree. Some foundational names were
    # independently declared by both libraries. Change only the namespace
    # token in the generated Fast sources. Keep the module paths unchanged.
    directory.mkdir(parents=True, exist_ok=True)
    if (directory / "Fast").is_symlink():
        raise RuntimeError("Expected an ordinary build directory")
    files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Fast.lean"]
    for path in sorted((NONCONVEX / "Fast").rglob("*.lean")):
        files.append(str(path.relative_to(NONCONVEX)))
    for name in files:
        raw = (NONCONVEX / name).read_bytes()
        if name.endswith(".lean"):
            if b"RecoveryMatrix" in raw:
                raise RuntimeError(f"Namespace already in use in {name}")
            raw = raw.replace(b"MatrixCompletion", b"RecoveryMatrix")
        dest = directory / name
        if dest.exists():
            if dest.read_bytes() != raw:
                raise RuntimeError(f"Unexpected contents at {dest}. Use an empty build directory.")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
    packages = directory / ".lake" / "packages"
    if not packages.exists():
        packages.parent.mkdir(exist_ok=True)
        packages.symlink_to((SAMPLING / ".lake" / "packages").resolve(), target_is_directory=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", type=Path, default=HERE / ".lake" / "comparison",
                    help="separate directory to cache the namespace-isolated build")
    build = ap.parse_args().build_dir.resolve()
    if build in (HERE, SAMPLING, NONCONVEX):
        raise RuntimeError("Use a separate build directory.")
    for project in (SAMPLING, NONCONVEX):
        if (project / "lean-toolchain").read_bytes() != (HERE / "lean-toolchain").read_bytes():
            raise RuntimeError("Different Lean versions")
    def packages(project):
        return json.loads((project / "lake-manifest.json").read_text())["packages"]
    if packages(SAMPLING) != packages(NONCONVEX):
        raise RuntimeError("Different dependency pins")
    run(["lake", "build", "MatrixCompletion.NAEnvelope", "MatrixCompletion.NAHiddenUpper"],
        cwd=SAMPLING)
    recovery = build / "recovery"
    prepare(recovery)
    run(["lake", "build", "Fast.RectMinimaxRate"], cwd=recovery)
    deps = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=SAMPLING, capture=True).strip()
    deps = [str((SAMPLING / p).resolve()) for p in deps.split(os.pathsep) if p]
    objects = build / "proof-objects"
    (objects / "Corollary3").mkdir(parents=True, exist_ok=True)
    search = [str(objects), str(recovery / ".lake" / "build" / "lib" / "lean"), *deps]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))
    modules = ["Corollary3/Rates", "Corollary3/Uniform", "Corollary3/Attainment",
               "Corollary3/Laws", "Corollary3"]
    for name in modules:
        print(f"Checking {name}.lean", flush=True)
        run(["lean", "-o", str(objects / (name + ".olean")), name + ".lean"], env=env)
    run(["lean", "Statement.lean"], env=env)
    run(["lean", "--run", "Replay.lean"], env=env)


if __name__ == "__main__":
    main()
