import itertools as I, re, functools, collections,json
from pathlib import Path
root=Path(__file__).parent
pats=re.findall(r'def p[1-6] := \(0b([01]+),0b([01]+)\)',(root/'lean/SimonProbe.lean').read_text(encoding='utf-8-sig'))
pairs=[(int(x,2),int(y,2)) for a,b in pats for x,y in [(a,b),(a,b[::-1]),(a[::-1],b),(a[::-1],b[::-1])]]
assert len(pairs)==24
def rotate(x,k):return ((x>>k)|(x<<(24-k))) & ((1<<24)-1)
def score(x,t):
    z=x
    for a in t:z&=rotate(x,a)
    return z.bit_count()
def canonical(t):
    P=(0,)+tuple(t)
    return min(tuple(sorted((x-a)%24 for i,x in enumerate(P) if j!=i)) for j,a in enumerate(P))
@functools.lru_cache(None)
def dc(t):
    return tuple(score(a,t)-score(b,t) for a,b in pairs)
def col(t):return dc(canonical(t))
def steps(t):
    a=list(t)
    yield t
    for j in range(3):
        a[j]=(a[j]+1)%24
        yield tuple(a)
S=set();N=collections.Counter();Ts=[];data={}
def getCertificate(rows,cts):
    for i,v in enumerate(rows):
        if all(z==0 for z in v):return 'A',(i,)
    for i,j in I.combinations(range(24),2):
        if all(abs(a)+abs(b)<=1 for a,b in zip(rows[i],rows[j])): return 'B',(i,j)
    good=[i for i,v in enumerate(rows) if max(map(abs,v))<=1]
    i=next(i for i in good if rows[i].count(1)<=1 and rows[i].count(-1)<=1)
    inds=tuple(next(j for j in good if rows[j][k]==0) for k in range(4))
    return 'C',(i,)+inds
for t in I.product(range(24),repeat=3):
    cts=[canonical(s) for s in steps(t)];rows=list(zip(*(dc(s) for s in cts)))
    C,idx=getCertificate(rows,cts);N[C]+=1
    for i in idx:
        for s in cts:
            S.add((i,*s))
            data[(i,*s)]=dc(s)[i]
    Ts.append((C,idx))
print(N,len(S),collections.Counter(x[0] for x in S))
print("nonzero",sum(x!=0 for x in data.values()))
(root/'evidence/certificate.json').write_text(json.dumps(dict(pairs=pairs,certs=Ts,entries=[(*k,v) for k,v in sorted(data.items())],stats=N),separators=(',',':')))

