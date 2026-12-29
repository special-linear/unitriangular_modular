"""Build the exact-diameter modules in dependency order, one Lake target at a time."""

import argparse
from pathlib import Path
import re
import subprocess
import tomllib


ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:(?:public|meta) +)*import +([\w.]+)", re.M)


def local_modules():
    """Index the package's Lean roots, including the separate computation directories."""
    with (ROOT / "lakefile.toml").open("rb") as f:
        libs = tomllib.load(f)["lean_lib"]
    sources = {}
    for lib in libs:
        directory = ROOT / lib.get("srcDir", ".")
        for root in lib.get("roots", [lib["name"]]):
            base = directory.joinpath(*root.split("."))
            sources[root] = base.with_suffix(".lean")
            if base.is_dir():
                for src in base.rglob("*.lean"):
                    name = ".".join(src.relative_to(directory).with_suffix("").parts)
                    sources[name] = src
    native = {lib["name"] for lib in libs if lib.get("precompileModules")}
    return sources, native


def plan(roots, sources, native):
    """Leave external dependencies and all cache decisions to Lake."""
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = sources.get(name)
        if src is None:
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
    parser.add_argument("modules", nargs="*", help="e.g. SevenFive or Results.SevenFive")
    args = parser.parse_args()
    sources, native = local_modules()
    roots = []
    for module in args.modules:
        name = module.removeprefix("ExactDiameters.")
        full = "ExactDiameters." + name
        if full not in sources and "." not in name:
            matches = [m for m in sources if m.startswith("ExactDiameters.") and m.endswith("." + name)]
            if len(matches) > 1:
                parser.error(f"ambiguous module {module!r}, use one of {', '.join(matches)}")
            if matches:
                full = matches[0]
        if full not in sources:
            parser.error(f"unknown exact-diameter module {module!r}")
        roots.append(full)
    targets = list(plan(roots or ["ExactDiameters"], sources, native))
    if not args.plan:
        return build(targets)
    for i, target in enumerate(targets, 1):
        print(f"[{i}/{len(targets)}] {target}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
