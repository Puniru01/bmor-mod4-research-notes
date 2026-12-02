#!/usr/bin/env python3
"""Portable exact checker for one cubic mod-4 prime-moment TSV certificate.

GCC/Clang and Python 3.10+ replay, in any directory containing these files:
  g++ -std=c++17 -O3 BMOR4_Cubic_Moments.cpp -o bmor4_cubic
  ./bmor4_cubic 8000000000 > cubic_8b.tsv
  python3 BMOR4_Cubic_Verify.py cubic_8b.tsv --n 8000000000 \
      --variance-upper --report cubic_8b_result.json

The Python checker uses only its standard library, with no Round-1 imports.
It independently sieves every table node <=sqrt(N), enumerates nontrivial
prime powers, and checks all subsequent rational interval calculations.
Large-node moments are supplied by the separately replayable C++ generator.
Neither program is a Lean kernel verification.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import comb,isqrt
from pathlib import Path
import hashlib,json

D=1<<60
LOWER=[F(0),F(1),F(-17,32),F(43,120)]
UPPER=[F(0),F(1),F(-1,2),F(1,3)]

def floorq(q):return q.numerator//q.denominator
def ceilq(q):return -floorq(-q)
def ceildiv(a,b):return -((-a)//b)
def require(ok,msg):
    if not ok:raise ValueError(msg)

def atanh_box(num,den):
    require(den>0 and 0<=3*num<=den,'atanh domain')
    lo,hi=D*num//den,ceildiv(D*num,den)
    a,b=D*num*num//(den*den),ceildiv(D*num*num,den*den)
    L=H=0
    for j in range(24):
        L+=2*lo//(2*j+1);H+=ceildiv(2*hi,2*j+1)
        lo,hi=lo*a//D,ceildiv(hi*b,D)
    H+=ceildiv(9*D,4*49*3**49)
    return L,H

LN2=atanh_box(1,3)
@lru_cache(None)
def log_box(n):
    require(n>0,'nonpositive log')
    e=n.bit_length()-1;u=1<<e
    lo,hi=atanh_box(n-u,n+u)
    return e*LN2[0]+lo,e*LN2[1]+hi

def primes_up_to(n):
    sieve=bytearray(b'\1')*(n+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:sieve[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(3,n+1,2) if sieve[p]]

def iroot(n,k):
    lo,hi=1,n
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**k<=n:lo=mid
        else:hi=mid-1
    require(lo**k<=n<(lo+1)**k,'integer root')
    return lo

def load(path,n):
    rows={}
    for line in path.read_text().splitlines():
        v,*m=map(int,line.split())
        require(v>=2 and v not in rows and len(m)==8 and min(m)>=0,'bad moment row')
        rows[v]=[m[:4],m[4:]]
    primes=primes_up_to(isqrt(n));sums=[[0]*4 for _ in range(2)]
    i=checked=0
    for v in sorted(v for v in rows if v<=isqrt(n)):
        while i<len(primes) and primes[i]<=v:
            p=primes[i];a=(p%4)//2
            for k in range(4):sums[a][k]+=p**k
            i+=1
        require(rows[v]==sums,f'small-node moment mismatch {v}');checked+=1
    rows[0]=rows[1]=[[0]*4 for _ in range(2)]
    return rows,primes,checked

def psi_box(n,rows,variance_upper=False):
    @lru_cache(None)
    def theta(x):
        out=[[0,0],[0,0]]
        while x>=2:
            l=x//2;C=l+x+1
            require(3*(x-l-1)<=C,'central radius')
            ll,lh=log_box(C)
            for a in range(2):
                m=[rows[x][a][j]-rows[l][a][j] for j in range(4)]
                require(min(m)>=0,'negative interval moment')
                cen=[F(sum(comb(j,k)*2**k*(-C)**(j-k)*m[k] for k in range(j+1)),C**j) for j in range(4)]
                lo=sum(q*z for q,z in zip(LOWER,cen))
                hi=sum(q*z for q,z in zip(UPPER,cen))
                if variance_upper and m[0]:
                    # P3-log >= 3*t^4/16, and sum(t^4) >= sum(t^2)^2/count.
                    require(cen[2]>=0,'negative central second moment')
                    hi-=F(3,16)*cen[2]**2/m[0]
                require(lo<=hi,'polynomial interval')
                out[a][0]+=floorq(D*lo+m[0]*(ll-LN2[1]))
                out[a][1]+=ceilq(D*hi+m[0]*(lh-LN2[0]))
            x=l
        return tuple(tuple(row) for row in out)
    out=[list(row) for row in theta(n)]
    power=[[0,0],[0,0]];events=[0,0];roots=[]
    for k in range(2,n.bit_length()+1):
        r=iroot(n,k)
        if r<3:break
        roots.append([k,r]);v=theta(r)
        if k%2:
            for a in range(2):
                for j in range(2):power[a][j]+=v[a][j]
                events[a]+=rows[r][a][0]
        else:
            for j in range(2):power[0][j]+=v[0][j]+v[1][j]
            events[0]+=rows[r][0][0]+rows[r][1][0]
    for a in range(2):
        for j in range(2):out[a][j]+=power[a][j]
    return out,power,events,roots

def analyse(path,n,variance_upper=False):
    rows,primes,checked=load(path,n)
    psi,powers,events,roots=psi_box(n,rows,variance_upper)
    direct=[[0,0],[0,0]];direct_events=[0,0]
    for p in primes:
        q=p*p;lo,hi=log_box(p)
        while q<=n:
            a=(q%4)//2
            direct[a][0]+=lo;direct[a][1]+=hi;direct_events[a]+=1
            q*=p
    require(events==direct_events,'power event count')
    for a in range(2):require(powers[a][0]<=direct[a][0]<=direct[a][1]<=powers[a][1],'power log bounds')
    dev=[[floorq(F(lo,D)-F(n,2)),ceilq(F(hi,D)-F(n,2))] for lo,hi in psi]
    budget=F(n,840*23)
    return {'n':n,'scale':str(D),'degree':3,'variance_upper':variance_upper,'nodes':len(rows)-2,'small_nodes_independently_checked':checked,
            'bytes':path.stat().st_size,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'psi_scaled_bounds':[[str(v) for v in row] for row in psi],
            'deviation_integer_enclosures':dev,
            'prime_counts':[str(rows[n][a][0]) for a in range(2)],
            'nontrivial_prime_power_events':events,'roots':roots,
            'seed_budget_using_log_23':str(budget),
            'seed_margin_floor':[floorq(budget-max(-F(lo,D)+F(n,2),F(hi,D)-F(n,2))) for lo,hi in psi],
            'lean_verified':False}

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('table',type=Path);ap.add_argument('--n',type=int,required=True)
    ap.add_argument('--report',type=Path)
    ap.add_argument('--variance-upper',action='store_true')
    a=ap.parse_args()
    require(a.n>=2,'n must be at least 2')
    r=analyse(a.table,a.n,a.variance_upper)
    s=json.dumps(r,ensure_ascii=False,indent=2)+'\n'
    if a.report:a.report.write_text(s)
    print(s,end='')
if __name__=='__main__':main()
