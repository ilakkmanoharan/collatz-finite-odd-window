import hashlib
import tempfile
import unittest
from pathlib import Path
from batch_gate import plan

class Tests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.root=Path(self.tmp.name)
        self.lid="T-demo.A01.Q01.L01"
    def tearDown(self):
        self.tmp.cleanup()
    def file(self,name,content):
        (self.root/name).write_bytes(content)
        return {"path":name,"sha256":hashlib.sha256(content).hexdigest()}
    def paper(self,name):
        return {"id":name,"source":self.file(name+".md",b"synthetic fixture"),"pdf":self.file(name+".pdf",b"%PDF-1.4\nfixture"),"reviewed":True}
    def fixture(self):
        l=self.lid;r=l+".R01";h=r+".H01";p=h+".P01"
        return {"schema":"lemmapilot.lemma-batch.v2","theory_id":"T-demo","area_id":"A01","question_id":"Q01","lemma_id":l,"classification":"private","parent_paper":self.paper("parent"),"components":[{"id":r,"kind":"reduction","parent_id":l,"statement":"reduce","status":"open","paper":self.paper("r")},{"id":h,"kind":"hypothesis","parent_id":r,"statement":"example","status":"open","paper":self.paper("h")},{"id":p,"kind":"proof","parent_id":h,"statement":"example","status":"candidate","paper":self.paper("p")}]}
    def test_stack(self):
        x=plan(self.fixture(),self.root);self.assertEqual([c["kind"] for c in x["components"]],["reduction","hypothesis","proof"]);self.assertEqual(x["batch"]["integration_tip"],x["components"][-1]["head"]);self.assertEqual(len(x["open_obligations"]),1)
    def test_unverified(self):
        m=self.fixture();m["components"][-1]["status"]="verified";self.assertRaises(ValueError,plan,m,self.root)
    def test_duplicate(self):
        m=self.fixture();m["components"][-1]["paper"]=m["components"][0]["paper"];self.assertRaises(ValueError,plan,m,self.root)
    def test_cycle(self):
        m=self.fixture();m["components"][0]["depends_on"]=[m["components"][-1]["id"]];self.assertRaises(ValueError,plan,m,self.root)
    def test_tamper(self):
        m=self.fixture();(self.root/"parent.md").write_text("changed");self.assertRaises(ValueError,plan,m,self.root)
    def test_statement(self):
        m=self.fixture();m["components"][-1]["statement"]="weakened";self.assertRaises(ValueError,plan,m,self.root)

    def test_stacked_base(self):
        result=plan(self.fixture(),self.root,"research/existing-parent")
        self.assertEqual(result["components"][0]["base"],"research/existing-parent")
        with self.assertRaises(ValueError):
            plan(self.fixture(),self.root,"bad..branch")
    def test_base_cannot_collide_with_any_generated_branch(self):
        manifest = self.fixture()
        result = plan(manifest, self.root)
        generated = [x["head"] for x in result["components"]] + [result["batch"]["head"]]
        for ref in generated:
            for base in (ref, ref.upper()):
                with self.subTest(base=base):
                    with self.assertRaisesRegex(ValueError, "stack base collides"):
                        plan(manifest, self.root, base)
        self.assertEqual(plan(manifest, self.root, "research/older-batch")["components"][0]["base"],
                         "research/older-batch")

    def test_immutable_toolchain(self):
        m=self.fixture()
        p=m["components"][-1]
        p["status"]="verified"
        p["lean_source"]=self.file("Proof.lean",b"example")
        p["verification"]={"source_sha256":p["lean_source"]["sha256"],"statement_sha256":hashlib.sha256(p["statement"].encode()).hexdigest(),"verdict":"pass","statement_match":True,"axiom_policy_pass":True,"declaration":"example","toolchain":"stable","checked_at":"2026-12-29T00:00:00Z","checker_url":"https://example.invalid/check","head_sha":"a"*40}
        with self.assertRaisesRegex(ValueError,"immutable"):
            plan(m,self.root)
        p["verification"]["toolchain"]="leanprover/lean4:v4.19.0"
        self.assertEqual(plan(m,self.root)["open_obligations"],[])

    def test_counterexample_without_proof(self):
        m=self.fixture()
        m["components"].pop()
        m["components"][-1]["status"]="counterexample"
        result=plan(m,self.root)
        self.assertEqual(result["open_obligations"],[m["components"][-1]["id"]])
        self.assertEqual(result["counterexample_hypotheses"],[m["components"][-1]["id"]])
    def test_verified_reduction_requires_own_receipt(self):
        m=self.fixture()
        r=m["components"][0]
        r["status"]="verified"
        with self.assertRaises(ValueError):
            plan(m,self.root)
        r["lean_source"]=self.file("Reduction.lean",b"example")
        r["verification"]={"source_sha256":r["lean_source"]["sha256"],"statement_sha256":hashlib.sha256(r["statement"].encode()).hexdigest(),"verdict":"pass","statement_match":True,"axiom_policy_pass":True,"declaration":"example","toolchain":"leanprover/lean4:v4.19.0","checked_at":"2026-12-29T00:00:00Z","checker_url":"https://example.invalid/check","head_sha":"a"*40}
        result=plan(m,self.root)
        self.assertEqual(result["components"][0]["status"],"verified")
        self.assertEqual(len(result["open_obligations"]),1)

if __name__=="__main__":unittest.main()

