"""Replay Borsuk-CP2 endpoints from source with `--trust=0` and `leanchecker --fresh`."""

from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


PROJECT = Path(__file__).resolve().parent
TOOLCHAIN_DIR = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1"
LEAN_EXE_SHA256 = "fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b"
LEANCHECKER_EXE_SHA256 = "1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f"
MATHLIB_REVISION = "d13f23b723b8a846827a245b89c10fc7d3f11612"

LOCAL_PURE_MODULES = (
    "BorsukCP2Model",
    "BorsukCP2UpperBound",
    "BorsukCP2UnitaryOrbit",
    "BorsukCP2VoronoiCounterexample",
    "BorsukCP2HermitianLowerBound",
)
FULL_MODULES_AFTER_OAI = LOCAL_PURE_MODULES + ("BorsukCP2Main",)


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def require_sha256(path: Path, expected: str) -> None:
    if sha256_file(path) != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def git_head(repository: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()


def verify_environment(build_dir: Path) -> tuple[Path, Path, dict[str, str]]:
    lean_bin = TOOLCHAIN_DIR / "bin"
    lean = lean_bin / "lean.exe"
    checker = lean_bin / "leanchecker.exe"
    require_sha256(lean, LEAN_EXE_SHA256)
    require_sha256(checker, LEANCHECKER_EXE_SHA256)

    manifest_path = PROJECT / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages_dir = PROJECT / manifest.get("packagesDir", ".lake/packages")
    cache_rel = Path(".lake", "build", "lib", "lean")

    mathlib_seen = False
    search_paths = [build_dir]
    for package in manifest["packages"]:
        name = package["name"]
        rev = package["rev"]
        directory = packages_dir / name
        if git_head(directory) != rev:
            raise RuntimeError(f"dependency checkout revision changed for {name}")
        if name == "mathlib":
            if rev != MATHLIB_REVISION:
                raise RuntimeError(f"mathlib revision {rev} != expected {MATHLIB_REVISION}")
            mathlib_seen = True
        if (directory / cache_rel).is_dir():
            search_paths.append(directory / cache_rel)
    if not mathlib_seen:
        raise RuntimeError("mathlib entry missing from lake-manifest.json")

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_paths))
    env["LEAN_SYSROOT"] = str(TOOLCHAIN_DIR)
    env["PATH"] = f"{lean_bin}{os.pathsep}{env.get('PATH', '')}"
    return lean, checker, env


def check_lease(policy_filename: str) -> dict:
    policy = json.loads((PROJECT / policy_filename).read_text(encoding="utf-8"))
    receipt_path = PROJECT / policy["receipt_path"]
    lease_path = receipt_path.with_suffix(receipt_path.suffix + ".lock")
    lease = json.loads(lease_path.read_text(encoding="utf-8"))
    if lease["pid"] != os.getppid() or lease["receipt_id"] != policy["receipt_id"]:
        raise RuntimeError("Paper Infrastructure execution lease does not match this verifier")
    return policy


def parse_axioms_output(text: str) -> dict[str, set[str]]:
    result: dict[str, set[str]] = {}
    for name, axioms in re.findall(
        r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", text, re.M
    ):
        result[name] = {ax.strip() for ax in axioms.split(",") if ax.strip()}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M):
        result.setdefault(name, set())
    return result


def compile_module(
    lean: Path,
    env: dict[str, str],
    root_dir: Path,
    src_file: Path,
    olean_out: Path,
    cwd: Path,
) -> str:
    olean_out.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(
        [str(lean), "--trust=0", f"--root={root_dir}", "-o", str(olean_out), str(src_file)],
        cwd=cwd,
        env=env,
        check=True,
        text=True,
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=600,
    )
    print(result.stdout, end="", flush=True)
    return result.stdout


def audit_endpoints(
    audited: dict[str, set[str]],
    endpoints: list[str],
    allowed_axioms: set[str],
) -> None:
    for endpoint in endpoints:
        if endpoint not in audited:
            raise RuntimeError(f"missing #print axioms output for {endpoint}")
        axioms = audited[endpoint]
        if "sorryAx" in axioms or not (axioms <= allowed_axioms):
            raise RuntimeError(f"unexpected axiom inventory for {endpoint}: {sorted(axioms)}")
        print(f"audited={endpoint}", flush=True)


def run_fresh_checker(
    checker: Path, env: dict[str, str], roots: tuple[str, ...], cwd: Path
) -> None:
    for root in roots:
        subprocess.run(
            [str(checker), "--fresh", "-v", root],
            cwd=cwd,
            env=env,
            check=True,
            timeout=7200,
        )


def verify_local_pure() -> None:
    policy = check_lease("borsuk-cp2-local-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    for mod in LOCAL_PURE_MODULES:
        src = (PROJECT / f"{mod}.lean").read_text(encoding="utf-8")
        if re.search(r"^\s*import\s+OAI\b", src, re.M):
            raise RuntimeError(f"local-pure module {mod}.lean must not import OAI")
        if re.search(r"^\s*import\s+Mathlib\s*$", src, re.M):
            raise RuntimeError(f"local-pure module {mod}.lean must use targeted Mathlib imports")
    print("local_pure_zero_oai_imports=verified", flush=True)

    with tempfile.TemporaryDirectory(prefix="borsuk_cp2_local_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        for mod in LOCAL_PURE_MODULES:
            compile_module(
                lean,
                env,
                PROJECT,
                PROJECT / f"{mod}.lean",
                build_dir / f"{mod}.olean",
                PROJECT,
            )

        audit_lines = [f"import {mod}" for mod in LOCAL_PURE_MODULES]
        audit_lines.extend(f"#print axioms {ep}" for ep in contract["endpoint_declarations"])
        audit_lean = build_dir / "LocalPureAudit.lean"
        audit_lean.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")

        audit_out = compile_module(
            lean,
            env,
            build_dir,
            audit_lean,
            build_dir / "LocalPureAudit.olean",
            build_dir,
        )
        audited = parse_axioms_output(audit_out)
        audit_endpoints(audited, contract["endpoint_declarations"], allowed_axioms)
        run_fresh_checker(checker, env, ("LocalPureAudit",), build_dir)
        print("borsuk_cp2_local_pure_fresh_kernel_replay=passed", flush=True)


def topo_sort_oai_modules() -> list[tuple[str, Path]]:
    manifest = json.loads((PROJECT / "oai-borsuk-upstream-manifest.json").read_text(encoding="utf-8"))
    entries = manifest["files"]
    if manifest.get("file_count") != 31 or len(entries) != 31:
        raise RuntimeError(f"expected 31 vendored OAI files, found {len(entries)}")

    total_bytes = 0
    modules: dict[str, Path] = {}
    for entry in entries:
        rel_path = Path(entry["path"])
        full_path = PROJECT / rel_path
        if not full_path.is_file():
            raise RuntimeError(f"missing vendored file {rel_path}")
        actual_size = full_path.stat().st_size
        if actual_size != entry["size"]:
            raise RuntimeError(f"size mismatch for {rel_path}: {actual_size} != {entry['size']}")
        require_sha256(full_path, entry["sha256"])
        total_bytes += actual_size
        modules[entry["module"]] = rel_path

    if total_bytes != manifest.get("total_bytes"):
        raise RuntimeError(f"total byte count mismatch: {total_bytes}")
    print(f"oai_upstream_manifest_verified={len(entries)}", flush=True)

    deps: dict[str, set[str]] = {mod: set() for mod in modules}
    rdeps: dict[str, list[str]] = {mod: [] for mod in modules}
    for mod, rel_path in modules.items():
        text = (PROJECT / rel_path).read_text(encoding="utf-8")
        for imp in re.findall(r"^\s*import\s+(OAI\.[A-Za-z0-9_.]+)", text, re.M):
            if imp not in modules:
                raise RuntimeError(f"untracked OAI import {imp} in {rel_path}")
            if imp not in deps[mod]:
                deps[mod].add(imp)
                rdeps[imp].append(mod)

    indegree = {mod: len(d) for mod, d in deps.items()}
    queue = deque(sorted(mod for mod, deg in indegree.items() if deg == 0))
    order: list[tuple[str, Path]] = []
    while queue:
        cur = queue.popleft()
        order.append((cur, modules[cur]))
        for nxt in sorted(rdeps[cur]):
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                queue.append(nxt)

    if len(order) != len(modules):
        raise RuntimeError("cycle detected in vendored OAI module imports")
    return order


def verify_full_kernel() -> None:
    policy = check_lease("borsuk-cp2-full-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])
    oai_order = topo_sort_oai_modules()

    with tempfile.TemporaryDirectory(prefix="borsuk_cp2_full_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)

        for mod, rel_path in oai_order:
            compile_module(
                lean,
                env,
                PROJECT,
                PROJECT / rel_path,
                build_dir / rel_path.with_suffix(".olean"),
                PROJECT,
            )

        outputs = []
        for mod in FULL_MODULES_AFTER_OAI:
            out = compile_module(
                lean,
                env,
                PROJECT,
                PROJECT / f"{mod}.lean",
                build_dir / f"{mod}.olean",
                PROJECT,
            )
            outputs.append(out)

        audited = parse_axioms_output("\n".join(outputs))
        audit_endpoints(audited, contract["endpoint_declarations"], allowed_axioms)
        run_fresh_checker(checker, env, ("BorsukCP2Main",), PROJECT)
        print("borsuk_cp2_full_fresh_kernel_replay=passed", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("local-pure", "full-kernel"),
        required=True,
        help="Verification scope to compile and freshly replay.",
    )
    args = parser.parse_args()
    if args.mode == "local-pure":
        verify_local_pure()
    else:
        verify_full_kernel()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
