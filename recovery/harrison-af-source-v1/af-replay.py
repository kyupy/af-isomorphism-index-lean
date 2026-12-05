#!/usr/bin/env python3
"""Offline exact replay of the unpacked AF source snapshot (Python >= 3.9, Unix).

Give an official Mathlib checkout with its locked packages and trusted artifacts.
A Git hash authenticates the source checkout, not the bytes of its object cache:
use official matching artifacts or build your own from those pinned sources.
The script never downloads, publishes, changes an input checkout, or imports
old project objects. New files are confined to the previously absent --out.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MANIFEST = "1999b4ee7931865de0334ca40a1d0ca7e1c1eb4f6b6430d6320826a0bfe1f358"
ORDER = "efb69739c1c7fdb40eee0f3550387a07b40e8a15fcca95e9bc0fc185f6472232"
MODULE = "AFReserveRecoveredClosed"
ROOT = MODULE + ".closed"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ENDPOINTS = [
    "AFHarrisonPlateauWitness.computable_verify",
    "AFHarrisonPlateauWitness.all_blocks_wf",
    "AFRecoveredHarrisonClassifier.positiveClassifier",
    "AFRecoveredHarrisonClassifier.recovered_orderType",
    ROOT,
]
OFFICIAL_GAPS = """
Mathlib.Order.DirectedInverseSystem
Mathlib.Algebra.Colimit.DirectLimit
Mathlib.Algebra.Colimit.Module
Mathlib.LinearAlgebra.FreeModule.PID
Mathlib.Computability.Primrec.Basic
Mathlib.Computability.Primrec.List
Mathlib.Data.Nat.PSub
Mathlib.Data.PFun
Mathlib.Computability.Partrec
Mathlib.Computability.PartrecCode
Mathlib.Computability.RecursiveIn
Mathlib.Order.Ideal
Mathlib.Order.CountableDenseLinearOrder
Mathlib.SetTheory.Ordinal.Rank
""".split()


def must(test, message):
    if not test:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def clean_checkout(path, revision, env):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", str(path), *args], env=env, text=True
        ).strip()

    must(Path(git("rev-parse", "--show-toplevel")).resolve() == path,
         f"Not the root of a Git checkout: {path}")
    must(git("rev-parse", "HEAD") == revision, f"Incorrect Git commit: {path}")
    must(not git("status", "--porcelain", "--untracked-files=no"),
         f"Tracked source modifications: {path}")


def executable(value):
    path = shutil.which(value)
    must(path is not None, f"Executable not found: {value}")
    # Keep argv[0]'s name when the executable is an Elan shim/symlink.
    return str(Path(path).absolute())


def qs(value):
    return json.dumps(str(value), ensure_ascii=False)


def lean_list(values):
    return "[" + ", ".join(qs(v) for v in values) + "]"


def gate_text(out, modules, official_roots):
    return f"""import {MODULE}
import Lean
open Lean Elab Command

private def auditName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

#eval show IO Unit from do
  let exact ← Lean.importModules #[{{module := auditName {qs(MODULE)}}}] {{}}
  let authored : List String := {lean_list(modules)}
  let approved : List String := {lean_list(official_roots)}
  let mut seen : List String := []
  for n in exact.allImportedModuleNames do
    let name := n.toString
    let p ← IO.FS.realPath (← Lean.findOLean n)
    if authored.contains name then
      unless p.toString == {qs(str(out) + "/")} ++ name ++ ".olean" do
        throw <| IO.userError s!"wrong project object for {{name}}: {{p}}"
      seen := name :: seen
    else
      unless approved.any (fun root => p.toString.startsWith (root ++ "/")) do
        throw <| IO.userError s!"unapproved import {{name}}: {{p}}"
  unless seen.length == authored.length && authored.all (fun x => seen.contains x) do
    throw <| IO.userError "terminal import did not reach every pinned authored module"
  IO.println s!"Authored import provenance: {{seen.length}} fresh objects"

run_cmd do
  let allowed : List Name := ({lean_list(AXIOMS)} : List String).map auditName
  let mod := auditName {qs(MODULE)}
  let terminal := auditName {qs(ROOT)}
  let env ← getEnv
  unless (env.getModuleIdxFor? terminal).map (·.toNat) ==
      (env.getModuleIdx? mod).map (·.toNat) do
    throwError "terminal theorem does not belong to the named module"
  for endpoint in ({lean_list(ENDPOINTS)} : List String).map auditName do
    unless env.contains endpoint do throwError "missing endpoint {{endpoint}}"
    let actual ← Lean.collectAxioms endpoint
    unless actual.size == allowed.length && allowed.all (fun a => actual.contains a) do
      throwError "unexpected axiom set for {{endpoint}}: {{actual.toList}}"
    logInfo m!"{{endpoint}}: {{actual.toList}}"
"""


def check_exact_export(path):
    sha = hashlib.sha256()
    namespace_ids, endpoint_ids = set(), set()
    theorem_ids = set()
    with path.open("rb") as f:
        line = f.readline()
        sha.update(line)
        meta = json.loads(line)["meta"]
        must(meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}
             and meta["format"]["version"] == "3.1.0"
             and meta["lean"]["githash"] == LEAN, "Unexpected export metadata")
        for line in f:
            sha.update(line)
            if b'"in":' in line and b'"str":' in line:
                row = json.loads(line)
                part = row["str"]
                if part["pre"] == 0 and part["str"] == MODULE:
                    namespace_ids.add(row["in"])
                if part["pre"] in namespace_ids and part["str"] == "closed":
                    endpoint_ids.add(row["in"])
            elif b'"thm":' in line:
                theorem_ids.add(json.loads(line)["thm"]["name"])
    must(len(endpoint_ids) == 1 and endpoint_ids <= theorem_ids,
         f"Export lacks a theorem declaration named {ROOT}")
    return sha.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--sources", required=True, type=Path,
                        help="Output directory from the snapshot's unpack.py")
    parser.add_argument("--out", required=True, type=Path, help="Must not exist")
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--repair-missing-official", action="store_true",
                        help="Compile known missing upstream modules into a fresh upstream overlay")
    parser.add_argument("--exporter")
    parser.add_argument("--exporter-sha256")
    parser.add_argument("--nanoda")
    parser.add_argument("--nanoda-sha256")
    args = parser.parse_args()

    must(os.name == "posix", "This replay script currently supports Unix paths")
    must(not os.path.lexists(args.out), f"Output already exists: {args.out}")
    src = args.sources.resolve(strict=True)
    mathlib = args.mathlib.resolve(strict=True)
    out = args.out.resolve()
    must(src.is_dir() and mathlib.is_dir(), "Sources and Mathlib must be directories")
    must(not (out.is_relative_to(src) or out.is_relative_to(mathlib)),
         "Use an output directory outside the source and Mathlib inputs")
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env.update(LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    lean = executable(args.lean)

    must(digest(args.manifest) == MANIFEST, "Wrong snapshot manifest bytes")
    manifest = json.loads(args.manifest.read_bytes())
    must((manifest["lean"], manifest["mathlib"], manifest["root"]) ==
         (LEAN, MATHLIB, ROOT), "Wrong toolchain or terminal in snapshot")
    pins = manifest["sources"]
    names = list(pins)
    intrinsic = "".join(f"{i:03d}\t{n}\t{pins[n]}\n" for i, n in enumerate(names, 1))
    must(len(names) == 193 and names[-1] == MODULE + ".lean"
         and hashlib.sha256(intrinsic.encode("utf-8")).hexdigest() == ORDER,
         "Wrong authored source inventory or build order")
    must({p.name for p in src.glob("*.lean")} == set(names),
         "Missing or unexpected Lean source in unpacked snapshot")
    modules = [n.removesuffix(".lean") for n in names]
    order_file = src / "build-order.txt"
    must(order_file.read_text(encoding="utf-8").splitlines() == modules,
         "Unpacked build-order.txt does not match the pinned order")
    for n, expected in pins.items():
        f = src / n
        must(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", n)
             and f.is_file() and not f.is_symlink() and digest(f) == expected,
             f"Missing, linked or changed source: {n}")
    must(not any(re.search(r"\.(?:olean|ilean|ir)(?:\.|$)", p.name)
                 for p in src.iterdir()), "Unexpected Lean build artifact in unpacked sources")

    clean_checkout(mathlib, MATHLIB, env)
    lock = json.loads((mathlib / "lake-manifest.json").read_bytes())
    pkgs = []
    for p in lock["packages"]:
        must(p["type"] == "git" and p.get("subDir") is None,
             f"Unexpected package kind in pinned lock: {p['name']}")
        package = (mathlib / ".lake/packages" / p["name"]).resolve(strict=True)
        clean_checkout(package, p["rev"], env)
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            pkgs.append(lib.resolve())
        # Some pinned packages are checkout-only and not needed by this target.
    cwd = mathlib

    def command(*argv, **kw):
        return subprocess.run(argv, cwd=cwd, env=env, check=True, **kw)

    def capture(*argv):
        return command(*argv, text=True, stdout=subprocess.PIPE).stdout.strip()

    must(capture(lean, "--githash") == LEAN, "Wrong Lean executable")
    lean_lib = Path(capture(lean, "--print-libdir")).resolve(strict=True)
    stock = (mathlib / ".lake/build/lib/lean").resolve(strict=True)
    must((stock / "Mathlib").is_dir(), "No trusted official Mathlib artifacts")
    addons = [args.exporter, args.exporter_sha256, args.nanoda, args.nanoda_sha256]
    must(not any(addons) or all(addons),
         "Independent verification needs both executables and their trusted SHA-256 pins")
    if all(addons):
        exporter = executable(args.exporter)
        checker = executable(args.nanoda)
        must(digest(Path(exporter)) == args.exporter_sha256
             and digest(Path(checker)) == args.nanoda_sha256,
             "Independent verifier binary pins do not match")
        must(capture(checker, "-h").splitlines()[0] == "nanoda_bin 0.4.17",
             "Expected NanoDa 0.4.17")

    def official_path(root, n):
        return root.joinpath(*n.split(".")).with_suffix(".olean")

    gaps = [n for n in OFFICIAL_GAPS if not official_path(stock, n).is_file()]
    must(not gaps or args.repair_missing_official,
         "Missing official artifacts; prepare the pinned Mathlib build, or use "
         "--repair-missing-official for these known gaps: " + ", ".join(gaps))

    must(all(os.pathsep not in str(p) and "\n" not in str(p)
             for p in [out, stock, *pkgs, lean_lib]), "Unsupported separator in an artifact path")
    out.mkdir()
    official = stock
    if gaps:
        # One coherent Mathlib namespace: a partial overlay would hide stock Mathlib.
        official = out / "_official"
        excluded = {official_path(stock, n) for n in gaps}
        for root, dirs, files in os.walk(stock / "Mathlib", followlinks=False):
            root = Path(root)
            must(not any((root / name).is_symlink() for name in dirs),
                 f"Unexpected symlinked upstream directory at {root}")
            target = official / root.relative_to(stock)
            target.mkdir(parents=True, exist_ok=True)
            for name in files:
                f = root / name
                if not any(f.name.startswith(x.stem + ".")
                           for x in excluded if x.parent == root):
                    (target / name).symlink_to(f)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [official, *pkgs]))
        with (out / "official-build.log").open("w", encoding="utf-8") as receipt:
            for n in gaps:
                file = mathlib.joinpath(*n.split(".")).with_suffix(".lean")
                obj = official_path(official, n)
                obj.parent.mkdir(parents=True, exist_ok=True)
                command(lean, "-j", "1", "-DwarningAsError=true", f"--root={mathlib}",
                        "-o", str(obj), str(file), stdout=receipt, stderr=subprocess.STDOUT)

    project = out / "project"
    project.mkdir()
    approved = [official, stock, *pkgs, lean_lib]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [project, official, *pkgs]))
    with (out / "native-build.log").open("w", encoding="utf-8") as receipt:
        for n, module in zip(names, modules):
            must(digest(src / n) == pins[n], f"Source changed since preflight: {n}")
            print(f">> {module}", file=receipt, flush=True)
            command(lean, "-j", "1", "-DwarningAsError=true", f"--root={src}", "-o",
                    str(project / (module + ".olean")), str(src / n),
                    stdout=receipt, stderr=subprocess.STDOUT)
    generated_gate = gate_text(project, modules, list(dict.fromkeys(approved)))
    (out / "CheckExact.lean").write_text(generated_gate, encoding="utf-8")
    with (out / "axiom-gate.log").open("w", encoding="utf-8") as receipt:
        command(lean, "-j", "1", "-DwarningAsError=true", "--stdin", text=True,
                input=generated_gate, stdout=receipt, stderr=subprocess.STDOUT)

    result = {
        "root": ROOT, "lean": LEAN, "mathlib": MATHLIB, "source_manifest_sha256": MANIFEST,
        "authored_order_sha256": ORDER, "authored_modules": len(modules),
        "upstream_packages": {p["name"]: p["rev"] for p in lock["packages"]},
        "rebuilt_official_modules": gaps,
        "terminal_source_sha256": pins[MODULE + ".lean"],
        "terminal_object_sha256": digest(project / (MODULE + ".olean")),
        "permitted_axioms": AXIOMS, "native_all_sources": "passed",
        "independent": "requested, not yet checked" if all(addons) else "not requested",
    }
    (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    if all(addons):
        export = out / "exact.ndjson"
        with export.open("wb") as data, (out / "export.log").open("wb") as log:
            command(exporter, MODULE, "--", ROOT, stdout=data, stderr=log)
        exported_hash = check_exact_export(export)
        opts = {
            "export_file_path": str(export), "use_stdin": False,
            "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True, "num_threads": 1,
            "print_success_message": True, "pp_to_stdout": False, "print_axioms": False,
        }
        cfg = out / "nanoda.json"
        cfg.write_text(json.dumps(opts, indent=2) + "\n", encoding="utf-8")
        log = out / "nanoda.log"
        with log.open("wb") as receipt:
            command(checker, str(cfg), stdout=receipt, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8").strip()
        must(re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", text),
             "NanoDa exited but did not report unqualified success; inspect nanoda.log")
        result.update(independent="passed", export_sha256=exported_hash,
                      exporter_sha256=args.exporter_sha256, nanoda_sha256=args.nanoda_sha256,
                      nanoda_result=text)
        (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    print(f"{ROOT}: see {out / 'receipt.json'}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as e:
        sys.exit(f"Replay failed: {e}")
