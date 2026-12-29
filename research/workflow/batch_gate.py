#!/usr/bin/env python3
"""Validate the two-level lemma batch contract; no network, submission, or Lean execution."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ID = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,159}$")
PIN = re.compile(r"^leanprover/lean4:(?:v\d+\.\d+\.\d+(?:-[A-Za-z0-9.-]+)?|nightly-\d{4}-\d{2}-\d{2})$")
HEX = re.compile(r"^[a-f0-9]{64}$")
SHA = re.compile(r"^[a-f0-9]{40}$")
STATES = {"open", "conditional", "candidate", "verified", "counterexample"}
KINDS = {"reduction", "hypothesis", "proof"}

def require(c, message):
    if not c:
        raise ValueError(message)

def identifier(value):
    require(isinstance(value, str) and ID.fullmatch(value), "invalid stable ID")
    return value

def checked_file(root, record):
    require(isinstance(record, dict), "missing paper file")
    rel = record.get("path")
    require(isinstance(rel, str) and rel and not Path(rel).is_absolute(), "invalid file path")
    require(".." not in Path(rel).parts and Path(rel).as_posix() == rel, "noncanonical artifact path")
    original = root.resolve() / rel
    p = original.resolve()
    require(p == original and p.is_relative_to(root.resolve()) and p.is_file(), f"missing or escaping file: {rel}")
    require(HEX.fullmatch(record.get("sha256", "")) and hashlib.sha256(p.read_bytes()).hexdigest() == record["sha256"], f"file hash mismatch: {rel}")
    return p

def paper(root, p, seen):
    require(isinstance(p, dict), "missing paper")
    pid = identifier(p.get("id"))
    require(pid not in seen, f"duplicate publication ID {pid}")
    seen.add(pid)
    md = checked_file(root, p.get("source"))
    pdf = checked_file(root, p.get("pdf"))
    require(md != pdf and pdf.suffix.lower() == ".pdf" and pdf.read_bytes().startswith(b"%PDF-"), f"missing PDF structure: {pid}")
    require(p.get("reviewed") is True, f"paper not review-ready: {pid}")

def valid_branch(base):
    if not isinstance(base, str) or not base or base.startswith("-") or "@{" in base:
        return False
    result = subprocess.run(["git", "check-ref-format", "--branch", base],
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=False)
    return result.returncode == 0 and result.stdout.decode().rstrip("\n") == base

def check_verification(root, item):
    """Validate receipt metadata for the exact reduction or proof, not truth."""
    cid = item["id"]
    e = item.get("verification", {})
    src = checked_file(root, item.get("lean_source"))
    require(src.suffix == ".lean", f"not a Lean file: {cid}")
    require(e.get("source_sha256") == item["lean_source"]["sha256"], f"wrong checked bytes: {cid}")
    require(e.get("statement_sha256") == hashlib.sha256(item["statement"].encode()).hexdigest(), f"statement hash mismatch: {cid}")
    require(e.get("verdict") == "pass" and e.get("statement_match") is True and e.get("axiom_policy_pass") is True, f"verification incomplete: {cid}")
    require(all(isinstance(e.get(k), str) and e[k].strip() for k in ("declaration","toolchain","checked_at","checker_url")), f"incomplete receipt: {cid}")
    require(PIN.fullmatch(e["toolchain"]), f"immutable Lean toolchain pin required: {cid}")
    require(SHA.fullmatch(e.get("head_sha", "")), f"missing verified commit: {cid}")
    require(e["checker_url"].startswith("https://"), f"invalid checker URL: {cid}")

def plan(manifest, root, base="main"):
    """Validated plan, not observed PRs. All evidence must subsequently be read live."""
    require(manifest.get("schema") == "lemmapilot.lemma-batch.v2", "wrong schema")
    lid = identifier(manifest["lemma_id"])
    for field in ("theory_id", "area_id", "question_id"):
        identifier(manifest.get(field))
    require(manifest.get("classification") in {"private", "public-safe"}, "classification missing")
    require(valid_branch(base), "invalid base branch")
    items = manifest.get("components")
    require(isinstance(items, list) and 1 <= len(items) <= 300, "bounded component list required")
    by_id = {}
    seen = set()
    paper(root, manifest.get("parent_paper"), seen)
    for item in items:
        cid = identifier(item.get("id"))
        require(cid not in by_id and cid != lid and cid.startswith(lid + "."), f"duplicate/out-of-batch component: {cid}")
        require(item.get("kind") in KINDS and item.get("status") in STATES, f"invalid kind/status: {cid}")
        require(isinstance(item.get("statement"), str) and item["statement"].strip(), f"missing statement: {cid}")
        paper(root, item.get("paper"), seen)
        by_id[cid] = item
    for cid, item in by_id.items():
        parent = item.get("parent_id")
        kind = item["kind"]
        if kind == "reduction":
            require(parent == lid, f"wrong reduction parent: {cid}")
        else:
            require(parent in by_id and by_id[parent]["kind"] == {"hypothesis":"reduction","proof":"hypothesis"}[kind], f"wrong hierarchy: {cid}")
            require(cid.startswith(parent + "."), f"non-hierarchical ID: {cid}")
        deps = item.get("depends_on", [])
        require(isinstance(deps, list) and len(deps) == len(set(deps)) and all(x in by_id and x != cid for x in deps), f"bad dependencies: {cid}")
        if kind == "proof":
            require(item["statement"] == by_id[parent]["statement"], f"proof statement differs from hypothesis: {cid}")
            if item["status"] == "verified":
                check_verification(root, item)
        elif item["status"] == "verified":
            if kind == "reduction":
                check_verification(root, item)
            else:
                require(any(x["kind"]=="proof" and x["parent_id"]==cid and x["status"]=="verified" for x in items), f"unsupported verified hypothesis: {cid}")
    reductions = [x for x in items if x["kind"] == "reduction"]
    require(reductions, "at least one reduction required")
    for r in reductions:
        require(any(x["kind"] == "hypothesis" and x["parent_id"] == r["id"] for x in items), f"reduction has no hypothesis: {r['id']}")
    for h in (x for x in items if x["kind"] == "hypothesis"):
        children = [x for x in items if x["kind"]=="proof" and x["parent_id"]==h["id"]]
        require(children or h["status"] in {"open","conditional","candidate","counterexample"}, f"missing proof or open obligation: {h['id']}")
        require(h["status"] != "counterexample" or not any(x["status"] == "verified" for x in children), f"contradictory hypothesis status: {h['id']}")
    order, remaining = [], set(by_id)
    while remaining:
        ready = sorted(cid for cid in remaining if set(by_id[cid].get("depends_on", [])) <= set(order) and (by_id[cid]["parent_id"] == lid or by_id[cid]["parent_id"] in order))
        require(ready, "cycle in component dependencies")
        order.extend(ready)
        remaining.difference_update(ready)
    # The external stack base must be distinct from every generated ref.
    # Otherwise a first component can target itself, the parent can target
    # itself, or the stack can cycle back through a later component.
    generated = {"research/" + cid.lower() for cid in order}
    generated.add("batch/" + lid.lower())
    require(base.casefold() not in {ref.casefold() for ref in generated},
            "stack base collides with a generated component or integration branch")
    stack = []
    predecessor = base
    for cid in order:
        item = by_id[cid]
        head = "research/" + cid.lower()
        require(all(x["head"] != head for x in stack), "case-insensitive branch collision")
        stack.append({"id":cid,"kind":item["kind"],"base":predecessor,"head":head,"paper_id":item["paper"]["id"],"status":item["status"],"draft":False})
        predecessor = head
    return {"lemma_id":lid,"classification":manifest["classification"],"components":stack,"batch":{"base":base,"head":"batch/"+lid.lower(),"integration_tip":predecessor,"paper_id":manifest["parent_paper"]["id"],"draft":False},"open_obligations":[x["id"] for x in items if x["kind"]=="hypothesis" and not any(p["kind"]=="proof" and p["parent_id"]==x["id"] and p["status"]=="verified" for p in items)],"counterexample_hypotheses":[x["id"] for x in items if x["kind"]=="hypothesis" and x["status"]=="counterexample"],"caveat":"Plan/receipt shape only. Counterexample labels are unverified metadata and do not clear open obligations. Independently read exact GitHub PR, checker and venue results; never infer publication or verification from JSON."}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("manifest",type=Path)
    p.add_argument("--base",default="main")
    a=p.parse_args()
    try:
        print(json.dumps(plan(json.loads(a.manifest.read_text()),a.manifest.parent,a.base),indent=2))
    except (OSError,ValueError,KeyError,TypeError) as e:
        p.exit(1,f"blocked: {e}\n")
if __name__ == "__main__":
    main()

