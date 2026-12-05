#!/usr/bin/env python3
"""Offline rebuild of the 265 authored Harrison–AF/index modules.

Requires the exact base replay helper, the two exact source archives (including
the ordinary and genuine terminal source modules in the extension folder),
and a pinned Lean/Mathlib installation. Python 3.9+, Unix. See the accompanying
instructions. The --verify-only preflight needs only the archive inputs.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = "1999b4ee7931865de0334ca40a1d0ca7e1c1eb4f6b6430d6320826a0bfe1f358"
BASE_ORDER = "efb69739c1c7fdb40eee0f3550387a07b40e8a15fcca95e9bc0fc185f6472232"
EXTRA = "d3438c88440e2633e773cf49507e2fa9d6e1a0e90c9ecd4c8613ec7840898b77"
EXTRA_ORDER = "96026cc23fbd2e0eb5fa1d145ab56d14c1cbaadb018acd757ee1c28821192625"
HELPER = "3b896510b21443efda445989504d721adb6f7d63785d527ecf027a9d8f8df8e8"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TERMINALS = {
    "AFExactNumericVerifiedJoin.lean":
        "a0e730d8aab9a09ff053dc1865644a39d4a900f72cb6701b8987d56ef301782e",
    "AFExactSemanticIndexComplete.lean":
        "af83ff0816eb9a700eb1613f2600be60b2c3aae143414b33ba963c0445462f53",
}
FINAL = "AFExactSemanticIndexComplete"
EXPORT_ROOTS = [
    "AFExactUpper.genuine_upper",
    "AFExactUpper.genuine_arithmetic_complete",
]
NATIVE_ROOTS = EXPORT_ROOTS + ["AFExactUpper.fits_iff_presents"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
REFERENCE_EXPORT = "d1fa629911496f0bd268e0ec53b78c4e5f276f86f2a0a086e48dba6d6f761edb"


def must(cond, explanation):
    if not cond:
        raise RuntimeError(explanation)


def byte_sha(data):
    return hashlib.sha256(data).hexdigest()


def read_regular(file):
    must(file.is_file() and not file.is_symlink(), f"Not an ordinary input file: {file}")
    return file.read_bytes()


def pinned_bytes(file, expected):
    data = read_regular(file)
    must(byte_sha(data) == expected, f"Wrong SHA-256: {file}")
    return data


def no_duplicate_keys(pairs):
    result = {}
    for k, v in pairs:
        must(k not in result, f"Duplicate JSON key: {k!r}")
        result[k] = v
    return result


def load_json(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)


def read_snapshot(directory, manifest_pin, order_pin, size):
    man = load_json(pinned_bytes(directory / "manifest.json", manifest_pin))
    must((man["lean"], man["mathlib"]) == (LEAN, MATHLIB), "Wrong snapshot toolchain")
    order = man["sources"]
    wire = "".join(f"{i:03d}\t{n}\t{h}\n" for i, (n, h) in enumerate(order.items(), 1))
    must(len(order) == size and byte_sha(wire.encode()) == order_pin, "Wrong authored order")
    assembled = {}
    for shard, expected in man["shards"].items():
        must(re.fullmatch(r"sources-\d+\.json", shard) is not None, "Unexpected shard name")
        part = load_json(pinned_bytes(directory / shard, expected))
        must(not assembled.keys() & part.keys(), "Repeated source across archive shards")
        assembled.update(part)
    must(assembled.keys() == order.keys(), "Archive source inventory mismatch")
    result = {}
    for filename, expected in order.items():
        must(re.fullmatch(r"[A-Za-z]\w*\.lean", filename, re.ASCII) is not None,
             f"Unexpected module file: {filename}")
        data = assembled[filename].encode("utf-8")
        must(byte_sha(data) == expected, f"Wrong source bytes: {filename}")
        result[filename.removesuffix(".lean")] = data
    return result


def authored_graph(sources):
    prev, direct = set(), {}
    pattern = re.compile(r"^[ \t]*(?:public[ \t]+)?import[ \t]+(.*)$", re.M)
    for name, data in sources.items():
        deps = set()
        for line in pattern.findall(data.decode("utf-8")):
            for dep in line.split("--", 1)[0].split():
                if dep in sources:
                    must(dep in prev, f"Invalid topological order: {name} imports {dep}")
                    deps.add(dep)
                else:
                    must(dep.split(".", 1)[0] in {"Mathlib", "Std"},
                         f"Unexpected authored/external import: {name} imports {dep}")
        prev.add(name)
        direct[name] = deps
    seen, todo = set(), [FINAL]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(direct[name])
    must(set(sources) - seen == {"AFUniformOracleMachine"},
         "Terminal authored closure differs from reference (only AFUniformOracleMachine is unused)")
    return seen


def helper_equal_import(path):
    # Helper was already checked byte-for-byte. Do not leave .pyc in its directory.
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("af_cold_helper_pinned", path)
    must(spec is not None and spec.loader is not None, f"Cannot load helper: {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    must((mod.LEAN, mod.MATHLIB, mod.AXIOMS) == (LEAN, MATHLIB, AXIOMS),
         "Helper constants do not match this release candidate")
    return mod


def put_tree(directory, sources, include_order=False):
    directory.mkdir()
    for name, data in sources.items():
        (directory / (name + ".lean")).write_bytes(data)
    if include_order:
        (directory / "build-order.txt").write_text(
            "".join(f"{name}\n" for name in sources), encoding="utf-8")


def dump(file, data):
    file.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def provenance_gate(helper, locations, reach, approved):
    join = helper.lean_list
    # Encode the expected module name/path pairs in manifest order.
    name_paths = list(locations.items())
    map_lit = "[" + ", ".join(
        f"({helper.qs(name)}, {helper.qs(str(path))})" for name, path in name_paths) + "]"
    return f"""import {FINAL}
import Lean
open Lean Elab Command

private def auditName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

run_cmd do
  let env ← getEnv
  let pinned : List (String × String) := {map_lit}
  let expected : List String := {join(sorted(reach))}
  let approved : List String := {join(approved)}
  let mut seen : List String := []
  for n in env.allImportedModuleNames do
    let name := n.toString
    let path ← liftIO do IO.FS.realPath (← Lean.findOLean n)
    let p := path.toString
    if let some (_, want) := pinned.find? (fun pair => pair.1 == name) then
      unless p == want do
        throwError "stale authored object for {{name}}: {{p}}"
      seen := name :: seen
    else
      unless approved.any (fun base => p.startsWith (base ++ "/")) do
        throwError "unapproved upstream object for {{name}}: {{p}}"
  unless seen.length == expected.length && expected.all (fun id => seen.contains id) do
    throwError "wrong authored import closure"
  logInfo m!"Authored import provenance: {{seen.length}} fresh objects"

  let allowed := ({join(AXIOMS)} : List String).map auditName
  let ownModule := auditName {helper.qs(FINAL)}
  for endpoint in ({join(NATIVE_ROOTS)} : List String).map auditName do
    unless env.contains endpoint do throwError "missing endpoint {{endpoint}}"
    unless (env.getModuleIdxFor? endpoint).map (·.toNat) ==
        (env.getModuleIdx? ownModule).map (·.toNat) do
      throwError "wrong owner module for {{endpoint}}"
    let actual ← Lean.collectAxioms endpoint
    unless actual.size == allowed.length && allowed.all (fun ax => actual.contains ax) do
      throwError "unexpected transitive axioms of {{endpoint}}: {{actual.toList}}"
    logInfo m!"{{endpoint}}: {{actual.toList}}"
"""


def inspect_export(path, allowed=EXPORT_ROOTS):
    # Check that both exact public names are theorem declarations (not merely names).
    checks = {x.split(".", 1)[1]: x for x in allowed}
    expected_ns = {x.split(".", 1)[0] for x in allowed}
    h, prefixes, seen, thms = hashlib.sha256(), {}, {}, set()
    with path.open("rb") as f:
        head = f.readline()
        h.update(head)
        meta = json.loads(head)["meta"]
        must(meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}
             and meta["format"]["version"] == "3.1.0"
             and meta["lean"]["githash"] == LEAN, "Wrong independent export metadata")
        for line in f:
            h.update(line)
            if b'"in":' in line and b'"str":' in line:
                item = json.loads(line)
                part = item["str"]
                prefix, suffix = part["pre"], part["str"]
                if prefix == 0 and suffix in expected_ns:
                    prefixes[item["in"]] = suffix
                if prefix in prefixes and suffix in checks:
                    full = prefixes[prefix] + "." + suffix
                    if checks[suffix] == full:
                        must(full not in seen, f"Conflicting export ID for {full}")
                        seen[full] = item["in"]
            elif b'"thm":' in line:
                thms.add(json.loads(line)["thm"]["name"])
    must(seen.keys() == set(allowed) and set(seen.values()) <= thms,
         "Independent export lacks an exact released theorem declaration")
    return h.hexdigest()


def scope(args):
    base = read_snapshot(args.base, BASE, BASE_ORDER, 193)
    ext = read_snapshot(args.extension, EXTRA, EXTRA_ORDER, 70)
    terminal = {f.removesuffix(".lean"): pinned_bytes(args.extension / f, h)
                for f, h in TERMINALS.items()}
    everything = {**base, **ext, **terminal}
    must(len(everything) == 265, "Overlapping authored module names")
    reach = authored_graph(everything)
    return base, ext, terminal, reach


def replay(args, base, ext, terminal, reach):
    must(os.name == "posix", "Unix path semantics required for this script")
    must(args.mathlib and args.out and args.base_helper, "Full replay needs Mathlib, output and helper")
    out = args.out.resolve()
    must(not os.path.lexists(args.out), f"Output already exists: {args.out}")
    mathlib = args.mathlib.resolve(strict=True)
    helper_file = args.base_helper.resolve(strict=True)
    for p in [args.base, args.extension, mathlib]:
        must(not out.is_relative_to(p.resolve()), f"Output must be outside input directory: {p}")
    pinned_bytes(helper_file, HELPER)
    helper = helper_equal_import(helper_file)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env.update(LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    lean = helper.executable(args.lean)
    # The exporter launches Lean by executable name. Use the pinned Lean first.
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", os.defpath)

    def run(*argv, **kwargs):
        return subprocess.run(argv, cwd=mathlib, env=env, check=True, **kwargs)

    def capture(*argv):
        return run(*argv, text=True, stdout=subprocess.PIPE).stdout.strip()

    must(capture(lean, "--githash") == LEAN, "Wrong Lean compiler")
    helper.clean_checkout(mathlib, MATHLIB, env)
    lock = load_json(read_regular(mathlib / "lake-manifest.json"))
    official_stock = (mathlib / ".lake" / "build" / "lib" / "lean").resolve(strict=True)
    lean_lib = Path(capture(lean, "--print-libdir")).resolve(strict=True)
    pkgs = []
    for info in lock["packages"]:
        must(info["type"] == "git" and info.get("subDir") is None, "Unsupported Lake package in lock")
        path = (mathlib / ".lake" / "packages" / info["name"]).resolve(strict=True)
        helper.clean_checkout(path, info["rev"], env)
        lib = path / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            pkgs.append(lib.resolve())
    official_roots = list(dict.fromkeys([official_stock, *pkgs, lean_lib]))
    all_authored = [*base, *ext, *terminal]
    for stock in official_roots:
        for authored in all_authored:
            # An upstream/library root carrying an authored module is not an acceptable cache.
            for extension in (".olean", ".olean.private", ".olean.server"):
                must(not os.path.lexists(stock / (authored + extension)),
                     f"Inherited authored object in upstream search path: {stock / (authored + extension)}")

    runner = [args.exporter, args.exporter_sha256, args.nanoda, args.nanoda_sha256]
    if args.native_only:
        must(not any(runner), "--native-only cannot take independent checker arguments")
    else:
        must(all(runner), "Two-kernel replay needs both executable paths and trusted SHA-256 pins")
        exporter, nano = helper.executable(args.exporter), helper.executable(args.nanoda)
        must(helper.digest(Path(exporter)) == args.exporter_sha256, "Wrong leanexport binary pin")
        must(helper.digest(Path(nano)) == args.nanoda_sha256, "Wrong NanoDa binary pin")
        must(capture(nano, "-h").splitlines()[0] == "nanoda_bin 0.4.17",
             "Expected NanoDa 0.4.17")

    out.mkdir()
    base_src, base_out = out / "base-src", out / "base"
    ext_src, ext_out = out / "ext-src", out / "ext"
    term_src, term_out = out / "terminal-src", out / "terminal"
    put_tree(base_src, base, include_order=True)
    put_tree(ext_src, ext)
    put_tree(term_src, terminal)
    cmd = [
        sys.executable, "-B", str(helper_file), "--manifest", str((args.base / "manifest.json").resolve()),
        "--sources", str(base_src), "--out", str(base_out), "--mathlib", str(mathlib), "--lean", lean,
    ]
    if args.repair_missing_official:
        cmd.append("--repair-missing-official")
    with (out / "base-replay.log").open("wb") as log:
        run(*cmd, stdout=log, stderr=subprocess.STDOUT)
    base_receipt = load_json(read_regular(base_out / "receipt.json"))
    must(base_receipt["native_all_sources"] == "passed" and base_receipt["authored_modules"] == 193,
         "Unexpected cold base receipt")
    base_obj = base_out / "project"
    stock = base_out / "_official" if base_receipt["rebuilt_official_modules"] else official_stock
    ext_out.mkdir()
    term_out.mkdir()
    # Do not reuse any authored module supplied by the caller or use a Lake project path.
    search = [term_out, ext_out, base_obj, stock, *pkgs]
    must(all(os.pathsep not in str(p) and "\n" not in str(p) for p in search),
         "Unsupported character in Lean search path")
    env["LEAN_PATH"] = os.pathsep.join(map(str, search))

    def build_all(modules, src, obj, file):
        with file.open("wb") as log:
            for name, want in modules.items():
                source = src / (name + ".lean")
                must(read_regular(source) == want, f"Staged source changed: {source}")
                print(f">> {name}", flush=True)
                log.write(f">> {name}\n".encode("utf-8"))
                log.flush()
                run(lean, "-j", "1", "-DwarningAsError=true", "-DmaxHeartbeats=2400000", f"--root={src}",
                    "-o", str(obj / (name + ".olean")), str(source), stdout=log, stderr=subprocess.STDOUT)

    build_all(ext, ext_src, ext_out, out / "extension-native.log")
    build_all(terminal, term_src, term_out, out / "terminal-native.log")
    locations = {name: directory / (name + ".olean")
                 for directory, mods in [(base_obj, base), (ext_out, ext), (term_out, terminal)]
                 for name in mods}
    for artifact in locations.values():
        must(artifact.is_file() and not artifact.is_symlink(), f"Missing clean object: {artifact}")
    gate = provenance_gate(helper, locations, reach, list(dict.fromkeys([stock, *official_roots])))
    (out / "CheckGenuine.lean").write_text(gate, encoding="utf-8")
    with (out / "native-gate.log").open("wb") as log:
        run(lean, "-j", "1", "-DwarningAsError=true", "-DmaxHeartbeats=2400000", "--stdin",
            input=gate.encode("utf-8"),
            stdout=log, stderr=subprocess.STDOUT)

    receipt = {
        "scope": "genuine fixed-target raw index set",
        "base_manifest_sha256": BASE, "extension_manifest_sha256": EXTRA,
        "source_counts": {"base": len(base), "extension": len(ext), "terminals": len(terminal)},
        "authored_terminal_closure": len(reach), "lean": LEAN, "mathlib": MATHLIB,
        "native": "passed", "native_roots": NATIVE_ROOTS, "permitted_axioms": AXIOMS,
        "terminal_sources_sha256": TERMINALS, "root_olean_sha256": helper.digest(locations[FINAL]),
        "independent": "not requested" if args.native_only else "pending",
    }
    dump(out / "receipt.json", receipt)
    if args.native_only:
        return

    export = out / "exact.ndjson"
    with export.open("wb") as data, (out / "export.log").open("wb") as log:
        run(exporter, FINAL, "--", *EXPORT_ROOTS, stdout=data, stderr=log)
    digest = inspect_export(export)
    cfg = out / "nanoda.json"
    dump(cfg, {
        "export_file_path": str(export), "use_stdin": False,
        "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True, "num_threads": 1,
        "print_success_message": True, "pp_to_stdout": False, "print_axioms": False,
    })
    log = out / "nanoda.log"
    with log.open("wb") as data:
        run(nano, str(cfg), stdout=data, stderr=subprocess.STDOUT)
    result = log.read_text(encoding="utf-8").strip()
    must(re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", result),
         "NanoDa did not record unqualified success")
    receipt.update(
        independent="passed", independent_roots=EXPORT_ROOTS, export_sha256=digest,
        same_export_bytes_as_reference=(digest == REFERENCE_EXPORT), export_bytes=export.stat().st_size,
        exporter_sha256=args.exporter_sha256, nanoda_sha256=args.nanoda_sha256, nanoda_result=result,
    )
    dump(out / "receipt.json", receipt)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", type=Path, required=True)
    p.add_argument("--extension", type=Path, required=True)
    p.add_argument("--base-helper", type=Path)
    p.add_argument("--verify-only", action="store_true")
    p.add_argument("--mathlib", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--lean", default="lean")
    p.add_argument("--repair-missing-official", action="store_true")
    p.add_argument("--native-only", action="store_true")
    p.add_argument("--exporter")
    p.add_argument("--exporter-sha256")
    p.add_argument("--nanoda")
    p.add_argument("--nanoda-sha256")
    args = p.parse_args()
    base, ext, terminal, reach = scope(args)
    print(f"Verified archives: {len(base)} base + {len(ext)} extension + {len(terminal)} terminal Lean sources;"
          f" {len(reach)} authored modules in the genuine import closure.")
    if args.verify_only:
        if args.base_helper:
            pinned_bytes(args.base_helper.resolve(strict=True), HELPER)
            print("Verified the exact base replay helper.")
        return
    replay(args, base, ext, terminal, reach)
    print(f"Read {args.out.resolve() / 'receipt.json'} for this run's verification results.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Replay failed: {exc}")
