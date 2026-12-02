#!/usr/bin/env python3
"""Exact external psi-interval checker for two prime counts per adaptive cell.

No first moments or stored endpoints.  Endpoints use only integer arithmetic.
Sieve output is external evidence, not a Lean theorem.  All logarithm bounds
and all target comparisons use integers in units 2^-50.  Floating point is
used only to display elapsed time.
"""
import argparse,gzip,hashlib,json,time
from collections import Counter
from decimal import Decimal,localcontext
from math import isqrt
from pathlib import Path

START=8_000_000_000
SCALE=1<<50
STOPS=(16_000_000_000,20_000_000_000,80_000_000_000)
REFERENCE_PI={
 8_000_000_000:(183889594,183894059),
 20_000_000_000:(441101890,441104825),
 80_000_000_000:(1662521926,1662537319),
 800_000_000_000:(15170671955,15170711571),
}
SEEDS={
 'cubic_variance':((3999896543,4000062722),(3999899439,4000065613)),
 'symmetric_200000':((3999800000,4000200000),(3999800000,4000200000)),
 'round1_precise':((3999986603,3999996105),(3999989500,3999999002)),
}

def ceildiv(a,b):
 assert b>0
 return -((-a)//b)

def next_right(left,end):
 d=32768 if left<STOPS[0] else 16384
 right=min(end,left+4*(left//(4*d)))
 for s in STOPS:
  if left<s<right:right=s
 assert left<right and left%4==right%4==0
 return right

def atanh_bounds(num,den):
 assert 0<=3*num<=den and den>0
 if not num:return 0,0
 pl=SCALE*num//den;ph=ceildiv(SCALE*num,den)
 zl=SCALE*num*num//(den*den);zh=ceildiv(SCALE*num*num,den*den)
 lo=hi=0
 for j in range(18):
  lo+=2*pl//(2*j+1);hi+=ceildiv(2*ph,2*j+1)
  pl=pl*zl//SCALE;ph=ceildiv(ph*zh,SCALE)
 hi+=ceildiv(9*SCALE,4*37*3**37)
 return lo,hi

LN2=atanh_bounds(1,3)
def log_bounds(n):
 assert n>=1
 e=n.bit_length()-1;u=1<<e
 lo,hi=atanh_bounds(n-u,n+u)
 return e*LN2[0]+lo,e*LN2[1]+hi

def primes_up_to(n):
 a=bytearray(b'\x01')*(n+1);a[:2]=b'\x00\x00'
 for p in range(2,isqrt(n)+1):
  if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
 return [p for p,x in enumerate(a) if x]

def powers(primes,end):
 result=[]
 for p in primes:
  if p==2:continue
  q,k=p*p,2
  ll,lh=log_bounds(p)
  while q<=end:
   if q>START:result.append((q,p,k,q%4//2,ll,lh))
   q*=p;k+=1
 result.sort()
 return result

def independent_counts(left,right,primes):
 odds=(right-left)//2
 alive=bytearray(b'\x01')*odds
 for p in primes:
  if p==2:continue
  if p*p>right:break
  q=max(p*p,(left//p+1)*p)
  if q%2==0:q+=p
  if q<=right:
   j=(q-left-1)//2
   alive[j::p]=bytes((odds-1-j)//p+1)
 return sum(alive[::2]),sum(alive[1::2])

def raw_lines(path,growing):
 opener=gzip.open if path.suffix=='.gz' else open
 with opener(path,'rb') as f:
  partial=b''
  while True:
   data=f.read(65536)
   if not data:
    if growing:
     time.sleep(0.1);continue
    if partial:yield partial
    return
   partial+=data
   lines=partial.split(b'\n');partial=lines.pop()
   yield from lines

def shown(x):
 with localcontext() as c:
  c.prec=50
  return str((Decimal(x)/Decimal(SCALE)).quantize(Decimal('0.000001')))

def verify(path,end,growing,report_dir):
 begin=time.monotonic()
 primes=primes_up_to(isqrt(end));pw=powers(primes,end);pi=0
 inc=[[0,0],[0,0]];cumulative_counts=[0,0]
 margins={name:[None,None] for name in SEEDS}
 at={name:[None,None] for name in SEEDS};sides={name:[None,None] for name in SEEDS}
 first_failure={name:None for name in SEEDS}
 counts=[0,0];powers_exp=Counter();power_count=[0,0]
 maxcount=0;maxwidth=0;rows=0;ascii_bytes=0
 digest=hashlib.sha256();event_digest=hashlib.sha256()
 l=START;last_log=log_bounds(l)
 lastleft=l
 while lastleft<end:
  r=next_right(lastleft,end)
  if r==end:break
  lastleft=r
 samples={START,16_000_000_000,20_000_000_000,80_000_000_000,lastleft}
 checked_samples=[]
 checkpoints=[]
 iterator=iter(raw_lines(path,growing))
 while l<end:
  try:line=next(iterator)
  except StopIteration:raise ValueError(f'missing rows after {l}')
  fields=tuple(map(int,line.split()))
  if len(fields)!=2:raise ValueError('expected exactly c1 c3')
  r=next_right(l,end);width=r-l
  c1,c3=fields
  assert 0<=c1<=width//4 and 0<=c3<=width//4
  if l in samples:
   assert fields==independent_counts(l,r,primes),(l,r,fields)
   checked_samples.append([l,r])
  canonical=f'{c1} {c3}\n'.encode()
  digest.update(canonical);ascii_bytes+=len(canonical)
  maxcount=max(maxcount,c1,c3);maxwidth=max(maxwidth,width)
  old=[x[0] for x in inc]
  right_log=log_bounds(r)
  for lane,c in enumerate(fields):
   inc[lane][0]+=c*last_log[0]
   inc[lane][1]+=c*right_log[1]
   cumulative_counts[lane]+=c
  while pi<len(pw) and pw[pi][0]<=r:
   q,p,k,lane,ll,lh=pw[pi]
   assert l<q<=r
   inc[lane][0]+=ll;inc[lane][1]+=lh
   power_count[lane]+=1;powers_exp[k]+=1
   event_digest.update(f'{q} {p} {k} {lane}\n'.encode())
   pi+=1
  budget=l*SCALE*SCALE//(840*right_log[1])
  for name,seeds in SEEDS.items():
   for lane,(sl,sh) in enumerate(seeds):
    dl=SCALE*(r//2-sl)-old[lane]
    du=SCALE*(sh-l//2)+inc[lane][1]
    worst=max(dl,du);margin=budget-worst
    if margins[name][lane] is None or margin<margins[name][lane]:
     margins[name][lane]=margin;at[name][lane]=l
     sides[name][lane]='lower' if dl>=du else 'upper'
    if margin<0 and first_failure[name] is None:
     first_failure[name]=dict(left=l,right=r,residue=1+2*lane,margin_scaled=margin)
  rows+=1;l=r;last_log=right_log
  if l in (20_000_000_000,80_000_000_000,end):
   result=dict(status='external exact-integer interval computation; not Lean checked',
    start=START,end=l,integer_count=l-START+1,rows=rows,
    grid=dict(first_denominator=32768,second_denominator=16384,change_at=16_000_000_000,
              formula='right=min(next stop,end,left+4*floor(left/(4*denominator)))',stops=STOPS),
    scale=SCALE,logarithm_terms=18,
    budget_formula='floor(left * scale^2 / (840 * log_upper_scaled(right)))',
    budget_justification='n >= left and log(n) <= log(right); no monotonicity of x/log(x) used',
    prime_counts_increment=cumulative_counts.copy(),
    prime_power_counts=power_count.copy(),prime_powers_by_exponent=dict(sorted(powers_exp.items())),
    prime_power_events_sha256=event_digest.hexdigest(),
    increment_interval_width_scaled=[x[1]-x[0] for x in inc],
    increment_interval_width_display=[shown(x[1]-x[0]) for x in inc],
    certificate=dict(max_prime_count=maxcount,max_cell_width=maxwidth,
       count_bits=maxcount.bit_length(),ascii_bytes=ascii_bytes,canonical_ascii_sha256=digest.hexdigest()),
    independently_sieved_cells=checked_samples.copy(),
    seed_cases={name:dict(seed_psi=SEEDS[name],passes=first_failure[name] is None,
       minimum_margin_scaled=margins[name].copy(),minimum_margin_floor=[x//SCALE for x in margins[name]],
       minimum_margin_display=[shown(x) for x in margins[name]],worst_cell_lefts=at[name].copy(),
       worst_sides=sides[name].copy(),first_failure=first_failure[name],
       endpoint_psi_scaled=[[sl*SCALE+inc[j][0],sh*SCALE+inc[j][1]] for j,(sl,sh) in enumerate(SEEDS[name])],
       endpoint_psi_integer_enclosures=[[(sl*SCALE+inc[j][0])//SCALE,ceildiv(sh*SCALE+inc[j][1],SCALE)] for j,(sl,sh) in enumerate(SEEDS[name])]) for name in SEEDS},
    seconds=round(time.monotonic()-begin,3))
   result['runtime_verification']={
    'count_data_origin':'full C segmented-prime sieve over every cell',
    'python_independent_check':'ordinary odd sieve on the listed sampled cells',
    'second_independent_full_range_sieve':False,
    'log_and_budget_arithmetic':'exact integers, scale 2^50',
    'lean_kernel_verification':False,
   }
   if l in REFERENCE_PI:
    expected=[REFERENCE_PI[l][j]-REFERENCE_PI[START][j] for j in range(2)]
    assert expected==cumulative_counts
    result['independent_quotient_sieve_total_check']={
     'start_counts':REFERENCE_PI[START],
     'end_counts':REFERENCE_PI[l],
     'differences':expected,'matches':True,
     'reference_origin':'separate count-only quotient sieve, audit_count_totals.c',
    }
   checkpoints.append(result)
   if report_dir:
    report_dir.mkdir(parents=True,exist_ok=True)
    (report_dir/f'counts_certificate_through_{l}.json').write_text(json.dumps(result,indent=2)+'\n')
   print(json.dumps(dict(checkpoint=l,rows=rows,max_prime_count=maxcount,
       cubic_minimum_margin=result['seed_cases']['cubic_variance']['minimum_margin_display'],
       broad_minimum_margin=result['seed_cases']['symmetric_200000']['minimum_margin_display'],
       seconds=result['seconds'])),flush=True)
 assert pi==sum(q<=end for q,*_ in pw)
 if not growing:
  try:extra=next(iterator)
  except StopIteration:extra=None
  if extra is not None:raise ValueError('extraneous count rows')
 return checkpoints[-1]

def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--counts',type=Path,required=True)
 p.add_argument('--end',type=int,default=800_000_000_000)
 p.add_argument('--growing',action='store_true')
 p.add_argument('--report-dir',type=Path,default=Path(__file__).parent)
 a=p.parse_args()
 assert START<a.end<=4_000_000_000_000 and a.end%4==0
 verify(a.counts,a.end,a.growing,a.report_dir)

if __name__=='__main__':main()
