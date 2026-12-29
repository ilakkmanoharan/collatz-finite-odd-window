import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from ops_gate import backup_compare, inventory, lean_plan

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

if __name__ == "__main__":
    unittest.main()
