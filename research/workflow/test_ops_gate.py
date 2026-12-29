import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from ops_gate import backup_compare, batch_plan, inventory, lean_plan

class TestOps(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.run_git("init", "-q")
        self.run_git("config", "user.name", "Test")
        self.run_git("config", "user.email", "test@example.invalid")
        path = self.root / "research/workflow"
        path.mkdir(parents=True)
        self.cfg = path / "repo-operations.json"
        self.write_cfg("research")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
        (self.root / "Proof.lean").write_text("theorem example : True := True.intro\n")
        self.commit()

    def tearDown(self):
        self.tmp.cleanup()

    def run_git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args])

    def commit(self):
        self.run_git("add", ".")
        self.run_git("commit", "-qm", "fixture")

    def write_cfg(self, role):
        self.cfg.write_text(json.dumps({"schema": "lemmapilot.repository-operations.v1",
            "repository": "fixture/example", "role": role, "visibility":"private",
            "official_submission_writer":"LemmaPilot PR Watch Police Automation",
            "paid_overage_usd":0,"private_release_default":"deny"}))

    def test_pinned_candidate(self):
        result = lean_plan(self.root, "Proof.lean", "example")
        self.assertEqual(result["status"], "candidate_not_checked")
        self.assertEqual(result["toolchain"], "leanprover/lean4:v4.19.0")
        self.assertEqual(inventory(self.root)["proof_verdict"], "not_checked")

    def test_dirty_blocked(self):
        (self.root / "Proof.lean").write_text("changed")
        with self.assertRaises(ValueError):
            lean_plan(self.root, "Proof.lean", "example")

    def test_backup_passive(self):
        self.write_cfg("backup")
        self.commit()
        with self.assertRaisesRegex(ValueError, "passive backup"):
            lean_plan(self.root, "Proof.lean", "example")

    def test_unpinned_blocked(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:stable")
        self.commit()
        with self.assertRaisesRegex(ValueError, "exact"):
            lean_plan(self.root, "Proof.lean", "example")

    def test_backup_distinguishes_tree_and_commit(self):
        record = {"head":"a"*40,"complete":True,"files":[{"path":"p","sha":"b"*40,"mode":"100644"}]}
        dst = {"head":"c"*40,"complete":True,"files":record["files"]+[{"path":"old","sha":"d"*40,"mode":"100644"}]}
        result = backup_compare(record,dst)
        self.assertTrue(result["tree_entry_match"])
        self.assertFalse(result["exact_commit_match"])
        self.assertEqual(result["destination_only_preserved"],["old"])
        self.assertFalse(backup_compare(record,{**dst,"files":[]})["tree_entry_match"])
        with self.assertRaises(ValueError):
            backup_compare(record,{**dst,"complete":False})

    def make_nested_batch(self, ignore_pdfs=False):
        packet=self.root/"packet"
        packet.mkdir()
        if ignore_pdfs:
            (self.root/".gitignore").write_text("*.pdf\n")
        def record(name, content):
            (packet/name).write_bytes(content)
            return {"path":name,"sha256":hashlib.sha256(content).hexdigest()}
        def paper(name):
            return {"id":name,"source":record(name+".md",b"fixture"),
                    "pdf":record(name+".pdf",b"%PDF-1.4"),"reviewed":True}
        lid="T-test.A01.Q01.L01"
        r=lid+".R01"; h=r+".H01"
        manifest={"schema":"lemmapilot.lemma-batch.v2","theory_id":"T-test","area_id":"A01",
                  "question_id":"Q01","lemma_id":lid,"classification":"private",
                  "parent_paper":paper("parent"),"components":[
                  {"id":r,"kind":"reduction","parent_id":lid,"status":"open","statement":"r","paper":paper("r")},
                  {"id":h,"kind":"hypothesis","parent_id":r,"status":"open","statement":"h","paper":paper("h")}]}
        (packet/"manifest.json").write_text(json.dumps(manifest))
        self.commit()

    def test_nested_manifest(self):
        self.make_nested_batch()
        result=batch_plan(self.root,"packet/manifest.json","research/existing")
        self.assertEqual(result["plan"]["batch"]["base"],"research/existing")
        self.assertEqual(result["submission_status"],"not_submitted")

    def test_ignored_artifacts_blocked(self):
        self.make_nested_batch(ignore_pdfs=True)
        with self.assertRaisesRegex(ValueError,"not a tracked file"):
            batch_plan(self.root,"packet/manifest.json")

if __name__ == "__main__":
    unittest.main()
