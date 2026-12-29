"""Build the exact-diameter modules in dependency order, one Lake target at a time."""

import argparse
from pathlib import Path
import re
import subprocess
import tomllib


ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:(?:public|meta) +)*import +([\w.]+)", re.M)


def plan(roots):
    """Leave external dependencies and all cache decisions to Lake."""
    with (ROOT / "lakefile.toml").open("rb") as f:
        libs = tomllib.load(f)["lean_lib"]
    native = {lib["name"] for lib in libs if lib.get("precompileModules")}
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        if not src.is_file():
            return
        for dep in IMPORT.findall(src.read_text(encoding="utf-8")):
            yield from visit(dep)
        yield name + ":shared" if name in native else "+" + name

    for name in roots:
        yield from visit(name)


def build(targets):
    """Ask Lake about cached groups, but only allow it to build one target at a time."""
    group_size = 32
    for start in range(0, len(targets), group_size):
        group = targets[start : start + group_size]
        # A cache miss is common on the first run. The ordinary builds below
        # will give full diagnostics and stop at the first failed target.
        if len(group) > 1 and subprocess.run(
            ["lake", "build", "--no-build", *group],
            cwd=ROOT,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        ).returncode == 0:
            print(f"[{start + 1}-{start + len(group)}/{len(targets)}] up to date", flush=True)
            continue
        for i, target in enumerate(group, start + 1):
            print(f"[{i}/{len(targets)}] {target}", flush=True)
            result = subprocess.run(["lake", "build", target], cwd=ROOT)
            if result.returncode:
                return result.returncode
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="show the targets without running Lake")
    parser.add_argument("modules", nargs="*", help="module names under ExactDiameters")
    args = parser.parse_args()
    roots = []
    for module in args.modules:
        name = module.removeprefix("ExactDiameters.")
        if not re.fullmatch(r"\w+", name) or not (ROOT / "ExactDiameters" / (name + ".lean")).is_file():
            parser.error(f"unknown exact-diameter module {module!r}")
        roots.append("ExactDiameters." + name)
    targets = list(plan(roots or ["ExactDiameters"]))
    if not args.plan:
        return build(targets)
    for i, target in enumerate(targets, 1):
        print(f"[{i}/{len(targets)}] {target}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
