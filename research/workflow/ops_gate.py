#!/usr/bin/env python3
"""Repository operational gate. No network, credentials, PR writes or paid jobs."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

SCHEMA = "lemmapilot.repository-operations.v1"
PIN = re.compile(r"^leanprover/lean4:(?:v\d+\.\d+\.\d+(?:-[A-Za-z0-9.-]+)?|nightly-\d{4}-\d{2}-\d{2})$")
SHA = re.compile(r"^[0-9a-f]{40}$")
ROLES = {"control", "research", "archive", "tracker", "backup"}


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def tracked(root):
    return sorted(os_path.decode("utf-8", "surrogateescape")
                  for os_path in git(root, "ls-files", "-z").split(b"\0") if os_path)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def safe_file(root, rel, paths):
    if rel not in paths or Path(rel).is_absolute() or ".." in Path(rel).parts or Path(rel).as_posix() != rel:
        raise ValueError(f"not a tracked file: {rel}")
    path = root / rel
    if path.resolve() != path or not path.resolve().is_relative_to(root.resolve()) or not path.is_file():
        raise ValueError(f"unsafe or missing file: {rel}")
    return path


def committed_file(root, rel, paths, head):
    path = safe_file(root, rel, paths)
    try:
        blob = git(root, "cat-file", "blob", f"{head}:{rel}")
    except subprocess.CalledProcessError as error:
        raise ValueError(f"not a committed regular file: {rel}") from error
    if blob != path.read_bytes():
        raise ValueError(f"working bytes differ from pinned commit: {rel}")
    return path


def batch_plan(root, manifest_rel, base="main"):
    from batch_gate import plan
    cfg = config(root)
    if cfg["role"] == "backup":
        raise ValueError("passive backup does not plan submissions")
    head = exact_head(root)
    paths = set(tracked(root))
    manifest = committed_file(root, manifest_rel, paths, head)
    value = json.loads(manifest.read_text(encoding="utf-8"))
    if cfg.get("visibility") == "public" and value.get("classification") != "public-safe":
        raise ValueError("private manifest is not eligible in a public repository")
    # Both CLIs use paths relative to the manifest, not the repo root.
    result = plan(value, manifest.parent, base)
    papers = [value["parent_paper"]] + [item["paper"] for item in value["components"]]
    records = [paper[field] for paper in papers for field in ("source", "pdf")]
    records += [item["lean_source"] for item in value["components"] if "lean_source" in item]
    for record in records:
        rel = (manifest.parent / record["path"]).relative_to(root).as_posix()
        path = committed_file(root, rel, paths, head)
        if digest(path) != record["sha256"]:
            raise ValueError(f"committed artifact hash mismatch: {rel}")
    return {"manifest_head": head, "manifest_sha256": digest(manifest),
            "plan": result, "proof_verdict": "not_independently_checked",
            "submission_status": "not_submitted"}


def config(root):
    path = root / "research/workflow/repo-operations.json"
    cfg = json.loads(path.read_text(encoding="utf-8"))
    if cfg.get("schema") != SCHEMA or cfg.get("role") not in ROLES:
        raise ValueError("invalid repo operations configuration")
    if cfg.get("official_submission_writer") != "LemmaPilot PR Watch Police Automation":
        raise ValueError("invalid official submission writer")
    if cfg.get("paid_overage_usd") != 0 or cfg.get("private_release_default") != "deny":
        raise ValueError("unsafe cost/privacy policy")
    return cfg


def exact_head(root):
    if git(root, "status", "--porcelain", "--untracked-files=normal").strip():
        raise ValueError("working tree is not clean; use a pinned clean checkout")
    head = git(root, "rev-parse", "HEAD").decode().strip()
    if not SHA.fullmatch(head):
        raise ValueError("unsupported commit identity")
    return head


def inventory(root):
    cfg = config(root)
    paths = tracked(root)
    return {"repository": cfg["repository"], "role": cfg["role"],
            "head": git(root, "rev-parse", "HEAD").decode().strip(),
            "tracked_paths": len(paths),
            "lean_files": [p for p in paths if p.endswith(".lean")],
            "toolchain_pins": [p for p in paths if Path(p).name == "lean-toolchain"],
            "workflow_files": [p for p in paths if p.startswith(".github/workflows/") and p.endswith((".yml", ".yaml"))],
            "proof_verdict": "not_checked",
            "note": "Inventory is not proof, submission, provenance, or backup verification."}


def lean_plan(root, rel, declaration):
    cfg = config(root)
    if cfg["role"] == "backup":
        raise ValueError("passive backup: check exact evidence at source, not a duplicate job")
    head = exact_head(root)
    paths = set(tracked(root))
    src = committed_file(root, rel, paths, head)
    if src.suffix != ".lean" or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", declaration):
        raise ValueError("invalid Lean source or declaration")
    pin = None
    for directory in [src.parent, *src.parent.parents]:
        if not directory.is_relative_to(root):
            break
        candidate = (directory / "lean-toolchain").relative_to(root).as_posix()
        if candidate in paths:
            pin = committed_file(root, candidate, paths, head)
            break
    if pin is None:
        raise ValueError("no pinned lean-toolchain found; select exact existing project checker")
    toolchain = pin.read_text(encoding="utf-8").strip()
    if not PIN.fullmatch(toolchain):
        raise ValueError("Lean version must be exact, not a moving label")
    return {"repository": cfg["repository"], "head": head, "path": rel,
            "source_sha256": digest(src), "declaration": declaration,
            "toolchain_path": pin.relative_to(root).as_posix(),
            "toolchain": toolchain, "toolchain_sha256": digest(pin),
            "status": "candidate_not_checked"}


def backup_compare(source, destination):
    """Compare inventories explicitly observed by a trusted reader for one pinned tree.
    Extra destination files are permitted and retained. No writes or deletes."""
    def validated(record):
        if not SHA.fullmatch(record.get("head", "")) or record.get("complete") is not True:
            raise ValueError("unverified or incomplete tree inventory")
        files = {}
        for item in record["files"]:
            path, sha, mode = item["path"], item["sha"], item["mode"]
            if (not path or Path(path).is_absolute() or ".." in Path(path).parts or
                    path in files or not SHA.fullmatch(sha) or
                    mode not in {"100644", "100755", "120000", "160000"}):
                raise ValueError("invalid tree entry")
            files[path] = (sha, mode)
        return files
    src, dst = validated(source), validated(destination)
    missing = sorted(set(src) - set(dst))
    changed = sorted(p for p in src.keys() & dst.keys() if src[p] != dst[p])
    return {"source_head": source["head"], "destination_head": destination["head"],
            "missing": missing, "different_blob_or_mode": changed,
            "destination_only_preserved": sorted(set(dst) - set(src)),
            "tree_entry_match": not (missing or changed),
            "exact_commit_match": source["head"] == destination["head"],
            "note": "Input inventories must be independently read from live pinned refs; LFS objects, submodule targets, other refs and history require separate verification."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("inventory")
    lp = commands.add_parser("lean-plan")
    lp.add_argument("path")
    lp.add_argument("declaration")
    batch = commands.add_parser("batch")
    batch.add_argument("manifest", type=Path)
    batch.add_argument("--base", default="main")
    bc = commands.add_parser("backup-compare")
    bc.add_argument("source_json", type=Path)
    bc.add_argument("destination_json", type=Path)
    args = parser.parse_args()
    try:
        root = args.root.resolve()
        if args.command == "inventory":
            result = inventory(root)
        elif args.command == "lean-plan":
            result = lean_plan(root, args.path, args.declaration)
        elif args.command == "batch":
            result = batch_plan(root, args.manifest.as_posix(), args.base)
        else:
            result = backup_compare(json.loads(args.source_json.read_text()),
                                    json.loads(args.destination_json.read_text()))
        print(json.dumps(result, indent=2, ensure_ascii=True))
        if args.command == "backup-compare" and not result["tree_entry_match"]:
            return 2
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"BLOCKED: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
