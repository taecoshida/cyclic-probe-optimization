import json,itertools,functools
from pathlib import Path
p=Path(__file__).parent
pairs=json.loads((p/'probe99_input.json').read_text())['pairs']
N=24;M=(1<<99)-1
def shifts(x,n):
    x=int(x,2)
    return [x & ((x>>i)|(x<<(n-i))) for i in range(n)]
R=[(shifts(x,N),shifts(y,N)) for x,y in pairs]
@functools.lru_cache(None)
def diff(a,b,c):
    return tuple((x[a]&x[b]&x[c]).bit_count()-(y[a]&y[b]&y[c]).bit_count() for x,y in R)
def mask(v):
    return sum((x!=0)<<i for i,x in enumerate(v))
def greedy(ms):
    ms=set(ms)
    out=[]
    while ms:
        i=max(range(99),key=lambda i:sum((m>>i)&1 for m in ms))
        if not any((m>>i)&1 for m in ms):raise Exception()
        out.append(i)
        ms={m for m in ms if not (m>>i)&1}
    return out
tmpl=[]
for a,b,c in itertools.product(range(24),repeat=3):
    masks=[mask(diff(a,b,c)),mask(diff(a,b,(c+1)%24)),mask(diff(a,(b+1)%24,(c+1)%24)),mask(diff((a+1)%24,(b+1)%24,(c+1)%24))]
    tmpl.append(M^functools.reduce(int.__or__,masks))
print("template greedy",greedy(tmpl),flush=True)
R2=[(shifts(''.join(i*2 for i in x),48),shifts(''.join(i*2 for i in y),48)) for x,y in pairs]
masks=set()
for a,b,c in itertools.combinations(range(1,48),3):
    q=mask(tuple((x[a]&x[b]&x[c]).bit_count()-(y[a]&y[b]&y[c]).bit_count() for x,y in R2))
    masks.add(q)
print("b2 masks",len(masks))
both=set(M^(a|b) for a,b in itertools.combinations_with_replacement(masks,2))
wit=greedy(both)
print("b2 greedy",wit)
wr={sum(((m>>i)&1)<<j for j,i in enumerate(wit)) for m in masks}
print("b2 witness masks",len(wr),sorted(wr))
print("b2 witness maximal masks", sorted(m for m in wr if not any(m!=v and m&v==m for v in wr)))
