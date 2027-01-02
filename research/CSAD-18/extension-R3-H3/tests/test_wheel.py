import sys,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from wheel import *
class WheelTests(unittest.TestCase):
    def test_wheel_order(self):
        for n in range(5,100):
            if gcd(n,6)!=1:continue
            a=[m for m in range(n,n+150) if gcd(m,6)==1]
            self.assertEqual(a,[wheel_lower(n,i) for i in range(len(a))])
            for i,x in enumerate(a):self.assertGreaterEqual(x,n-1+3*i)
    def test_local_ninth_bound(self):
        for q in range(4,1000):
            self.assertLessEqual((3*q+1)**9*(q-3),(3*q)**9*q)
    def test_minimum_residues(self):
        for n in range(2,5000):
            if n%12 not in (7,11):
                if n%3==0:continue # not in any positive cycle with an odd step
                self.assertTrue(step(n)<n or step(step(n))<n)
            else:self.assertEqual(n%4,3)
    def test_cap_monotone_and_scan(self):
        for k in range(1,100):
            o=maximum_cycle_odd(k)
            self.assertTrue(all(cap(k,j)<=cap(k,j+1) for j in range(o)))
        x=scan_periods(100,256)
        self.assertEqual(x['periods_covered'],sum(max_min_candidate(cap(k,maximum_cycle_odd(k)))<256 for k in range(1,101)))
    def test_exact_product(self):
        for n in (7,11,13,17,25):
            for o in range(1,20):
                p,q=wheel_upper_product(n,o)
                # Integral comparison with telescoping ninth-power cap.
                self.assertLessEqual((n-4)*p**9,(n-4+3*o)*q**9)
    def test_replay_small(self):
        x=replay(10000,10000)
        self.assertEqual(x['nonclearing_count'],0)
        self.assertEqual(x['candidate_minima'],sum(n%12 in (7,11) for n in range(2,10000)))
if __name__=='__main__':unittest.main()
