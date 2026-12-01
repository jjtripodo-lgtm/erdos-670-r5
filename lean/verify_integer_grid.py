#!/usr/bin/env python3
"""Check one explicit numerator array against the actual fixed-grid certificate.
Input JSON: {"d":5,"q":27,"cap":[249,250],"points":[[...],...]}.
cap is the rational coefficient of n², not an absolute diameter. No floats.
This checker does not generate the huge witnesses from the existential proof.
"""
import itertools, json, sys
from fractions import Fraction

def step(q,a,b):
    t=a+b-q*q
    return a<b and t>0 and 4*a*b<t*t

def verify(obj):
    q,d=obj["q"],obj["d"]
    if type(q) is not int or type(d) is not int or q<=0 or d<1: raise ValueError("Q/dimension")
    cap=obj["cap"]
    if type(cap) is not list or len(cap)!=2 or any(type(v) is not int for v in cap) or cap[1]<=0 or cap[0]<0: raise ValueError("cap")
    rows=obj["points"]
    if type(rows) is not list: raise ValueError("site array")
    n=len(rows)
    if any(type(v) is not list or len(v)!=d or any(type(z) is not int for z in v) for v in rows): raise ValueError("noninteger or wrong-dimension coordinate")
    Cnum=q*cap[0]*n*n; den=cap[1]
    if any(abs(z)*den>Cnum for v in rows for z in v): raise ValueError("coordinate height")
    sqs=sorted(sum((a-b)**2 for a,b in zip(x,y)) for x,y in itertools.combinations(rows,2))
    if sqs and sqs[0]<=q*q: raise ValueError("short or duplicate site")
    if sqs and sqs[-1]*den**2>Cnum**2: raise ValueError("diameter")
    if not all(step(q,a,b) for a,b in zip(sqs,sqs[1:])): raise ValueError("non-strict or repeated unordered length")
    return {"n":n,"d":d,"q":q,"edges":len(sqs),"min_square":sqs[0] if sqs else None,"max_square":sqs[-1] if sqs else None,"cap":str(Fraction(*cap))}
def test():
    count=0
    for q in range(1,9):
        for a in range(80):
            for b in range(80):
                u=b-a-q*q
                if step(q,a,b)!=(u>0 and 4*q*q*a<u*u): raise RuntimeError((q,a,b))
                count+=1
    for q,cap in [(27,[249,250]),(10**6,[85369,100000])]:
        rows=[[k*(q+1),0,0,0,0] for k in (0,1,4,6)]
        o=dict(d=5,q=q,cap=cap,points=rows);v=verify(o)
        if v['n']!=4 or v['edges']!=6: raise RuntimeError(o)
        for bad in ([[k*q,0,0,0,0] for k in (0,1,4,6)],rows[:3]+rows[:1],
                    [[k*(q+1),0,0,0,0] for k in (0,1,2,5)],rows[:3]+[[q*1000,0,0,0,0]]):
            try: verify(dict(o,points=bad))
            except ValueError: pass
            else: raise RuntimeError(("accepted mutant",bad))
    print(f"PASS: {count} ordered radical-sign controls; two exact bounded 4-site certificates, eight rejected source mutants.")
if __name__=="__main__":
    if sys.argv[1:] == ["--self-test"]: test()
    elif len(sys.argv)==2:
        with open(sys.argv[1]) as fp: print(json.dumps(verify(json.load(fp)),sort_keys=True))
    else: raise SystemExit(__doc__)
