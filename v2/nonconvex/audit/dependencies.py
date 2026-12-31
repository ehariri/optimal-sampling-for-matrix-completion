#!/usr/bin/env python3
"""Audit Fast's sources, resolved imports, and local proof references.

Run python3 audit/dependencies.py after lake build. The fast --source-only
check also works before installing Lean. Use Python 3.9+ with no extra packages.
For kernel replay and transitive axiom checks run audit/Replay.lean separately.
The lexical check is specific to these sources. It is not a general Lean parser.
The object checks assume a fresh build and do not authenticate compiled binaries.
"""

import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PKGS = ROOT / ".lake/packages"
BUILD = Path(".lake/build/lib/lean")
VERSION = "4.24.0"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
# SHA-256 of the sorted compact JSON, including every transitive revision and URL.
LOCK = "de72fde3becc60307d0b953a4d3d564d1fec6296c2cab442880185e3447748b5"
LAKEFILE = f'''name = "fast-matrix-completion"
defaultTargets = ["Fast"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"

[[lean_lib]]
name = "Fast"'''
PACKAGES = {
    "Mathlib": "mathlib", "Batteries": "batteries", "Aesop": "aesop",
    "Qq": "Qq", "ProofWidgets": "proofwidgets", "Plausible": "plausible",
    "LeanSearchClient": "LeanSearchClient", "ImportGraph": "importGraph", "Cli": "Cli",
}
FORBIDDEN = re.compile(
    r"\b(?:axioms?|sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|"
    r"unsafe|partial|opaque|implemented_by|extern|run_tac|run_cmd|initialize|"
    r"builtin_initialize|elab|elab_rules|macro|macro_rules|syntax)\b|#(?:eval|run)\b")
OPTION = re.compile(
    r"set_option\s+((?:synthInstance\.)?maxHeartbeats|maxRecDepth)\s+\d+(?:\s+in)?"
    r"|set_option\s+(linter\.unusedSectionVars)\s+false\s+in")
# Require paths in the declaration bodies themselves, including implicit arguments.
PATHS = {
    "Fast.Optimal.optimal": (
        "Fast.SingleMask.accepted", "Fast.Isometry.rip_failure",
        "Fast.Quantized.rounded_failure", "Fast.Numerics.Computation.calculation",
        "Fast.Patterns.matching_mass", "Fast.Duhamel.coeff_mem"),
    "Fast.Rect.physical_optimal": (
        "Fast.Patterns.matching_mass", "Fast.NestedTrace.trace", "Fast.Rect.pinned_failure",
        "Fast.RectCore.step_eq", "Fast.RectRuntime.run_spec", "Fast.RectLaw.project"),
    "Fast.Rect.Recovers.scores": ("Fast.Rect.Control.scores",),
    "Fast.RectMinimax.full_class": (
        "Fast.LowerBound.lower_bound", "Fast.RectMinimax.decoder_success"),
    "Fast.Rect.square": (
        "Fast.RectRuntime.execute_spec", "Fast.RectLaw.both_laws",
        "Fast.RectTrajectory.coupled_observed", "Fast.Sharp.frame_test",
        "Fast.Recovery.Run.Event.exact_limit"),
    "Fast.RectMinimax.minimax_order": (
        "Fast.Rect.at_rate", "Fast.RectMinimax.decoder_success",
        "Fast.LowerBound.Law.variance", "MatrixCompletion.Minimax.signed_rectangular_family"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def run(*cmd):
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8", check=True)
    return result.stdout


def pins():
    require(read("lean-toolchain").strip() == f"leanprover/lean4:v{VERSION}", "unexpected Lean pin")
    require(not (ROOT / "lakefile.lean").exists(), "unexpected lakefile.lean")
    require(read("lakefile.toml").strip() == LAKEFILE, "unexpected Lake configuration")
    manifest = json.loads(read("lake-manifest.json"))
    digest = hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode())
    require(digest.hexdigest() == LOCK, "lake-manifest.json differs from the pinned manifest")
    revs = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(set(revs) == set(PACKAGES.values()) and revs["mathlib"] == MATHLIB, "unexpected pins")
    print(f"Lean {VERSION}  mathlib {MATHLIB}  {len(revs)} locked Git packages")
    return revs


def uncomment(text):
    """Preserve line numbers through nested block comments and strings."""
    depth = 0
    for line in text.splitlines():
        out = []
        i = 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                out.append(" ")
                i += 2
            elif depth:
                if line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif line.startswith("--", i):
                break
            elif line[i] == '"':
                m = re.match(r'"(?:[^"\\]|\\.)*"', line[i:])
                require(m, "unsupported multiline string")
                out.append(" ")
                i += m.end()
            else:
                out.append(line[i])
                i += 1
        yield "".join(out).strip()
    require(depth == 0, "unclosed block comment")


def sources():
    files = [Path("Fast.lean")]
    for path in sorted((ROOT / "Fast").rglob("*")):
        require(not path.is_symlink(), f"symlink in source tree {path}")
        if path.suffix == ".lean":
            files.append(path.relative_to(ROOT))
    imports, options = {}, collections.Counter()
    for file in files:
        name = ".".join(file.with_suffix("").parts)
        require(name not in imports and not (ROOT / file).is_symlink(), f"invalid module {file}")
        imports[name] = []
        for number, line in enumerate(uncomment(read(file)), 1):
            where = f"{file}:{number}"
            hit = FORBIDDEN.search(line)
            if hit:
                raise ValueError(f"{where} disallowed token {hit.group()}")
            if re.search(r"\bset_option\b", line):
                match = OPTION.fullmatch(line)
                require(match, f"{where} unrecognized option {line}")
                options[match[1] or match[2]] += 1
            if re.search(r"\bimport\b", line):
                match = re.fullmatch(r"import\s+((?:Fast|Mathlib)(?:\.\w+)*)", line)
                require(match, f"{where} unrecognized import {line}")
                imports[name].append(match[1])
    local = {n: [s for s in deps if s.split(".")[0] == "Fast"] for n, deps in imports.items()}
    require(sorted(local["Fast"]) == sorted(set(imports) - {"Fast"}), "Fast.lean coverage mismatch")
    done, active = set(), set()

    def visit(name):
        require(name in imports, f"missing module {name}")
        require(name not in active, f"cyclic import at {name}")
        if name not in done:
            active.add(name)
            for dep in local[name]:
                visit(dep)
            active.remove(name)
            done.add(name)

    visit("Fast")
    edges = sum(map(len, local.values()))
    print(f"{len(done)} local modules including Fast  {edges} local import edges  "
          f"{sum(map(len, imports.values())) - edges} explicit Mathlib imports")
    print("Project token scan passed. Option settings", dict(sorted(options.items())))
    return imports


def checkouts(revs):
    tracked = {}
    for package, revision in sorted(revs.items()):
        git = ("git", "--no-optional-locks", "-C", str(PKGS / package))
        require(run(*git, "rev-parse", "HEAD").strip() == revision, f"{package} checkout mismatch")
        run(*git, "diff", "--quiet", "HEAD", "--")
        tracked[package] = set(run(*git, "ls-files", "-z").split("\0"))
    print("All package HEADs match the lock. Tracked files have no Git differences.")
    return tracked


def compiled(imports, tracked):
    require((ROOT / BUILD / "Fast.olean").is_file(), "run lake build first")
    lines = run("lake", "env", "lean", "--run", "audit/Dependencies.lean").splitlines()
    tag, version, sysroot = json.loads(lines[0])
    require(tag == "toolchain" and version == VERSION, "Lean version mismatch")
    roots = {n: Path(sysroot) / "lib/lean" for n in ("Lean", "Init", "Std", "Lake")}
    roots.update({n: PKGS / p / BUILD for n, p in PACKAGES.items()})
    roots["Fast"] = ROOT / BUILD
    roots = {n: path.resolve() for n, path in roots.items()}
    counts, loaded, records = collections.Counter(), set(), {}
    repeats = 0
    base_copies = set()
    for line in lines[1:]:
        tag, module, *data = json.loads(line)
        if tag == "base_copy":
            base_copies.add(module)
        elif tag == "module":
            path, deps = data
            top = module.split(".")[0]
            require(top in roots, f"unexpected root {module}")
            counts[top] += 1
            stem = module.replace(".", "/")
            expected = roots[top] / (stem + ".olean")
            require(Path(path).resolve(strict=True) == expected, f"unexpected object path {path}")
            if top in PACKAGES:
                require(stem + ".lean" in tracked[PACKAGES[top]], f"untracked module {module}")
            if top == "Fast":
                require(module in imports and deps == ["Init", *imports[module]],
                        f"compiled imports differ from source for {module}")
                loaded.add(module)
        else:
            require(tag == "declaration" and module in loaded, "invalid declaration record")
            name, kind, safety, typ, body = data
            require(kind not in ("axiom", "opaque"), f"local {kind} {name}")
            require(safety == "safe" or (kind == "def" and safety == "partial"
                    and name.endswith("._unsafe_rec")), f"{safety} declaration {name}")
            record = kind, safety, set(typ), set(body)
            if name in records:
                require(records[name] == record, f"inconsistent references for {name}")
                repeats += 1
            records[name] = record
    require(loaded == set(imports), f"missing objects {sorted(set(imports) - loaded)}")
    safe = {n for n, (_, s, _, _) in records.items() if s == "safe"}
    require(base_copies <= safe, "unexpected runtime overlap with kernel base")
    for name in safe:
        _, _, typ, body = records[name]
        require(typ <= safe and body <= safe, f"runtime helper referenced by {name}")
    print("Resolved module roots", dict(sorted(counts.items())))
    print(f"{len(safe)} distinct safe local names  {repeats} repeated records  "
          f"{len(records) - len(safe)} generated ._unsafe_rec helpers")
    print(f"{len(base_copies)} identical names in the external kernel base  "
          f"{len(safe - base_copies)} new safe names for replay")
    for name in sorted(base_copies):
        print(f"Identical type, level parameters and value in the base  {name}")
    print("No local axioms, opaque declarations, or safe references to runtime helpers.")
    return {n: records[n][3] for n in safe}


def paths(graph, start, goals):
    require(start in graph, f"missing declaration {start}")
    prev, todo = {start: None}, collections.deque([start])
    while todo:
        here = todo.popleft()
        for dep in sorted(graph[here]):
            if dep not in prev:
                prev[dep] = here
                todo.append(dep)
    print(f"{start} reaches {len(prev) - 1} other local names through body references")
    for goal in goals:
        require(goal in prev, f"no body path from {start} to {goal}")
        path = [goal]
        while path[-1] != start:
            path.append(prev[path[-1]])
        print("  " + " -> ".join(reversed(path)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="only check pins and sources")
    parser.add_argument("--path", nargs=2, metavar=("FROM", "TO"), action="append",
                        help="also require and print a body-reference path")
    args = parser.parse_args()
    if args.source_only and args.path:
        parser.error("--path requires compiled objects")
    revs = pins()
    imports = sources()
    if args.source_only:
        print("Source-only audit passed. Compiled modules and checkouts were not checked.")
        return
    graph = compiled(imports, checkouts(revs))
    for start, goals in PATHS.items():
        paths(graph, start, goals)
    for start, goal in args.path or ():
        paths(graph, start, [goal])
    print("Dependency audit passed. See audit/Replay.lean for kernel replay and axiom checks.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        sys.exit(f"Dependency audit failed. {err}")
