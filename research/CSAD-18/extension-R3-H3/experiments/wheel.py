"""Exact integer finite-cycle screen for CSAD-18.R3 extension; shortcut map."""
import argparse, json
from math import gcd

def step(x):
    return (3*x+1)//2 if x&1 else x//2

def maximum_cycle_odd(k):
    p,o=1,0
    while 3*p<2**k:
        p*=3;o+=1
    return o

def cap(k,o):
    a,b=2**k,3**o
    assert b<a and o>=0
    return min(1+o*b**3//(a**3-b**3),4+3*o*b**9//(a**9-b**9))

def wheel_lower(n,i):
    assert n%6 in (1,5)
    return n+6*(i//2)+(0 if i%2==0 else (4 if n%6==1 else 2))

def wheel_upper_product(n,o):
    p,q=1,1
    for i in range(o):
        x=wheel_lower(n,i)
        p*=3*x+1;q*=3*x
    return p,q

def max_min_candidate(c):
    # Largest integer <= cap compatible with the proven minimum residues.
    return max((c-((c-r)%12) for r in (7,11)), default=0)

def scan_periods(limit,cutoff):
    a=b=a3=b3=a9=b9=1;o=0
    first=None;worst3=(0,0,0);worst9=(0,0,0);excluded=0;outside=[]
    strongest_improvement=(0,0,0,0)
    for k in range(1,limit+1):
        a<<=1;a3<<=3;a9<<=9
        while 3*b<a:
            b*=3;b3*=27;b9*=19683;o+=1
        c3=1+o*b3//(a3-b3)
        c9=4+3*o*b9//(a9-b9)
        c=max_min_candidate(min(c3,c9))
        if c3>worst3[2]:worst3=(k,o,c3)
        if c9>worst9[2]:worst9=(k,o,c9)
        if c3-c9>strongest_improvement[3]:strongest_improvement=(k,o,c3,c3-c9)
        if c<cutoff:
            excluded+=1
        else:
            if first is None:first=(k,o,c3,c9,c)
            outside.append((k,o,c))
    return dict(max_period_screened=limit,old_cap_max=worst3,wheel_cap_max=worst9,
                largest_old_minus_wheel=strongest_improvement,first_not_covered=first,
                consecutive_periods_covered=(first[0]-1 if first else limit),
                periods_covered=excluded,uncovered_periods=outside)

def replay(cutoff,steps,start=2):
    count=total=maximum=0;witness=None;errors=[]
    for n in range(max(7,start+((3-start)%4)),cutoff,4): # n mod 4 = 3; discard multiples of 3
        if n%3==0:continue
        count+=1;x=n
        for j in range(1,steps+1):
            x=step(x)
            if x<n:break
        else:
            errors.append(n)
            continue
        total+=j
        if j>maximum:maximum=j;witness=n
    return dict(inclusive_minimum_start=start,exclusive_minimum_cutoff=cutoff,max_steps=steps,candidate_minima=count,
                descent_steps=total,max_first_descent=maximum,first_max_witness=witness,
                nonclearing_count=len(errors),nonclearing_seeds=errors[:100])

def main():
    p=argparse.ArgumentParser();p.add_argument('--cutoff',type=int,default=2**26);p.add_argument('--periods',type=int,default=40000);p.add_argument('--steps',type=int,default=10000);p.add_argument('--start',type=int,default=2);a=p.parse_args()
    print(json.dumps({'period_screen':scan_periods(a.periods,a.cutoff),'minimum_replay':replay(a.cutoff,a.steps,a.start)},indent=2))
if __name__=='__main__':main()
