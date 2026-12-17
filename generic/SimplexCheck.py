"""Independent enumeration of positive compositions of b=P+h at the new bound."""
import random, itertools as I, json
rng=random.Random(20261217)
def val(word,A):
    n=len(word)
    return sum(all(word[(t-a)%n] for a in A) for t in range(n))
def expand(word,b):
    return tuple(x for x in word for _ in range(b))
def compositions(b,h):
    if h==1:
        if b>0: yield (b,)
        return
    for x in range(1,b-h+2):
        for v in compositions(b-x,h-1):
            yield (x,)+v
def case(n,h,P):
    b=P+h
    pairs=[(tuple(rng.randrange(2) for _ in range(n)),tuple(rng.randrange(2) for _ in range(n))) for _ in range(P)]
    q=sorted(rng.randrange(n) for _ in range(h-1))
    order=list(range(h-1));rng.shuffle(order)
    Q=q[:];cols=[]
    for z in [None]+order:
        if z is not None: Q[z]=(Q[z]+1)%n
        cols.append([val(x,[0]+Q)-val(y,[0]+Q) for x,y in pairs])
    rows=list(zip(*cols)); S={i for i,r in enumerate(rows) if any(r)}
    for tried,w in enumerate(compositions(b,h),1):
        gaps=[sum(a*c for a,c in zip(w,r)) for r in rows]
        if {i for i,g in enumerate(gaps) if g}==S: break
    else: raise AssertionError('no composition found')
    s=[0]*(h-1);r=b
    for j,k in enumerate(order):
        r-=w[j];s[k]=r
    A=[0]+[a*b+e for a,e in zip(q,s)]
    assert len(set(A))==h and min(A)==0 and max(A)<n*b
    assert gaps==[val(expand(x,b),A)-val(expand(y,b),A) for x,y in pairs]
    return len(S),tried
def main():
    count=trials=covered=maxtries=0
    for n,h,P in I.product(range(2,8),range(2,6),range(1,7)):
        for _ in range(10):
            s,t=case(n,h,P); count+=1; trials+=t;covered+=s;maxtries=max(maxtries,t)
    print(json.dumps(dict(cases=count,covered_pair_template_incidences=covered,composition_points_tried=trials,max_tries=maxtries,mismatches=0,seed=20261217,bound='b=P+h'),indent=2))
if __name__=='__main__': main()
