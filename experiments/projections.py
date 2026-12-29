#!/usr/bin/env python3
"""Exact counts and parallel deletion on rational half-angle triples."""
from math import gcd
from itertools import combinations
import argparse

def directions(H):
    return [(a,b) for b in range(1,H+1) for a in range(-H,H+1) if a and gcd(a,b)==1]

def ratio(a,b):
    d = gcd(a,b) * (1 if b>0 else -1)
    return (a//d,b//d)

def triples(H,parity):
    for c,d in directions(H):
        if abs(c)==d: continue
        h=max(abs(c),d)
        odd=parity and c*d%2
        rows=[]
        for a,b in directions((1+odd)*H//h):
            if max(abs(a),b)*h>H and a*b%2==0: continue
            p=(a*d+c*b,b*d-c*a,a*d-c*b,b*d+c*a)
            if 0 in p: continue
            rows.append(((a,b),tuple(ratio(i,j) for i,j in combinations(p,2))))
        if len(rows)>1:
            yield (c,d),rows

def test(H,parity=False,minimum=2):
    fibers=list(triples(H,parity))
    # Each ordered off-diagonal pair of directions in a slope fiber
    # is one triple. Store the second directions in a bit mask.
    live=[[(1<<len(L))-1 ^ (1<<i) for i in range(len(L))] for t,L in fibers]
    ids={}
    blocks=[]
    for t,L in fibers:
        blocks.append([[ids.setdefault(x,len(ids)) for x in v] for _,v in L])
    n=sum(len(b)*(len(b)-1) for b in blocks)
    sizes=[]
    while True:
        alive=sum(v.bit_count() for z in live for v in z)
        if not alive: break
        sizes.append(alive)
        new=[z.copy() for z in live]
        counts=[]
        for j in range(6):
            # Map bit positions to a common alphabet of ratios.
            masks=[]
            for rows,b in zip(live,blocks):
                full=sum(1<<s[j] for s in b)
                def translate(v):
                    if v.bit_count()*2>len(b):
                        return full ^ translate(((1<<len(b))-1)^v)
                    out=0
                    while v:
                        bit=v&-v
                        out|=1<<b[bit.bit_length()-1][j]
                        v^=bit
                    return out
                masks.append([translate(v) for v in rows])
            for i in range(6):
                table=[[0]*len(ids) for _ in range(minimum)]
                for b,z in zip(blocks,masks):
                    for s,v in zip(b,z):
                        k=s[i]
                        for h in range(minimum-1,0,-1):
                            table[h][k]|=table[h-1][k]&v
                        table[0][k]|=v
                counts.append(sum(v.bit_count() for v in table[0]))
                for b,d,z in zip(blocks,new,masks):
                    rev={s[j]:1<<r for r,s in enumerate(b)}
                    for r,(s,v) in enumerate(zip(b,z)):
                        bad=v & ~table[-1][s[i]]
                        if bad==v:
                            d[r]=0
                        else:
                            while bad:
                                bit=bad&-bad
                                d[r]&=~rev[bit.bit_length()-1]
                                bad^=bit
        if len(sizes)==1: initial=counts
        if live==new: break
        live=new
    singles=sum(len(b) for b in blocks)
    print(H, 'parity' if parity else 'plain', 'triples',n, 'directions',singles,
          'max pair',max(initial), 'min ratio',round(n/max(singles,max(initial)),6),
          'surviving at each round',sizes+([] if alive else [0]),flush=True)
    if alive and alive<=48:
        for (t,L),z in zip(fibers,live):
            for r,v in enumerate(z):
                if v:
                    for j in range(len(L)):
                        if v>>j&1: print(t,L[r][0],L[j][0])

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('heights',nargs='*',type=int,default=[8,12,16,24,32,48])
    parser.add_argument('--minimum',type=int,default=2)
    args=parser.parse_args()
    assert args.minimum>0
    for H in args.heights:
        for parity in (False,True):
            test(H,parity,args.minimum)
