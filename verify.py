#!/usr/bin/env python3
"""Exact checks for Middle Betti numbers in dimension five.

Characteristic 0 denotes Q. The degree certificate is exhaustive in its
proved finite range. The module examples test consequences of the general
arguments, which are proved in the paper.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement as multisets
from math import comb
from collections import Counter


def require(ok, label):
    if not ok:
        raise ValueError(label)


def value(a, p):
    return a % p if p else a


def inverse(a, p):
    if not p:
        return Fraction(1, a)
    return pow(a, -1, p)


def accum(z, i, a, p):
    b = value(z.get(i, 0) + a, p)
    if b:
        z[i] = b
    elif i in z:
        del z[i]


def extend(z, v, a, p):
    for i, b in v.items():
        accum(z, i, a*b, p)


def act(X, v, p):
    z = {}
    for i, a in v.items():
        extend(z, X[i], a, p)
    return z


def reduce_vec(v, basis, p, full=False):
    v = {i:value(a,p) for i,a in v.items() if value(a,p)}
    left = {}
    while v:
        i = min(v)
        if i not in basis:
            if not full:
                return v
            left[i] = v.pop(i)
        else:
            extend(v, basis[i], -v[i], p)
    return left


def pivots(cols, p):
    # Each vector is a sparse column. Pivots are normalized.
    P = {}
    for col in cols:
        u = reduce_vec(col, P, p)
        if u:
            i = min(u)
            b = inverse(u[i], p)
            P[i] = {j:value(x*b,p) for j,x in u.items()}
    return P


def rank(cols, p):
    return len(pivots(cols,p))


def path(X, v, indices, p):
    for d, j in enumerate(indices):
        v = act(X[d][j], v, p)
    return v


def check_layers(n, p, h, X):
    require(len(X)==len(h) and h and all(a>0 for a in h), 'terminal layer')
    for d, layer in enumerate(X):
        out = h[d+1] if d+1<len(h) else 0
        require(len(layer)==n and all(len(x)==h[d] for x in layer), 'action size')
        for x in layer:
            for v in x:
                require(all(0<=j<out for j in v), 'action range')
        if out:
            for i,j in combinations(range(n),2):
                for a,b in zip(layer[i], layer[j]):
                    require(act(X[d+1][j],a,p)==act(X[d+1][i],b,p), 'commutation')


def module(n, p, g, rels, cap=12):
    # Generators in degree zero. Each column consists of triples
    # (integer coefficient, generator index, tuple of variable indices).
    by = {}
    for r in rels:
        d = len(r[0][2])
        require(d>0 and all(len(u)==d and 0<=i<g and all(0<=x<n for x in u)
                            for a,i,u in r), 'homogeneous columns')
        by.setdefault(d, []).append(r)
    h,X = [g],[]
    for d in range(1,cap+1):
        # M_d = (V x M_{d-1}) modulo commuting squares and new relations.
        def equations():
            if d>1:
                for i,j in combinations(range(n),2):
                    for a,b in zip(X[-1][i],X[-1][j]):
                        z = {(j,k):c for k,c in a.items()}
                        z.update({(i,k):-c for k,c in b.items()})
                        yield z
            for r in by.get(d,[]):
                z = {}
                for a,i,u in r:
                    for k,b in path(X,{i:1},u[:-1],p).items():
                        accum(z,(u[-1],k),a*b,p)
                yield z
        P = pivots(equations(),p)
        keys = [(i,j) for i in range(n) for j in range(h[-1])]
        ids = {k:j for j,k in enumerate(k for k in keys if k not in P)}
        # Back substitution once per pivot.
        image = {k:{j:1} for k,j in ids.items()}
        for k in sorted(P,reverse=True):
            z = {}
            for j,a in P[k].items():
                if k!=j:
                    extend(z,image[j],-a,p)
            image[k]=z
        X.append([[image[i,j] for j in range(h[-1])] for i in range(n)])
        if not ids:
            check_layers(n,p,h,X)
            for r in rels:
                if len(r[0][2])<=len(X):
                    z = {}
                    for a,i,u in r:
                        extend(z,path(X,{i:1},u,p),a,p)
                    require(not z, 'relations act by zero')
            return n,p,tuple(h),X
        h.append(len(ids))
    raise ValueError('unresolved support')


def koszul(M):
    n,p,h,X=M
    B=[{} for _ in range(n+1)]
    for d,m in enumerate(h):
        for i in range(n+1):
            B[i][d+i]=m*comb(n,i)
    for d,layer in enumerate(X[:-1]):
        for i in range(1,n+1):
            def diff():
                for I in combinations(range(n),i):
                    for a in range(h[d]):
                        z={}
                        for j,x in enumerate(I):
                            for b,c in layer[x][a].items():
                                z[I[:j]+I[j+1:],b]=(-1)**j*c
                        yield z
            r=rank(diff(),p)
            B[i][d+i]-=r
            B[i-1][d+i]-=r
    B=tuple({j:a for j,a in row.items() if a} for row in B)
    hilbert(n,h,B)
    t=sum(B[-1].values())
    independent=sum(a-rank(({(j,k):b for j,x in enumerate(layer)
                              for k,b in x[i].items()} for i in range(a)),p)
                    for a,layer in zip(h,X))
    require(independent==t,'socle')
    return B


def hilbert(n,h,B):
    require(len(B)==n+1 and all(a>0 for row in B for a in row.values()), 'Betti sign')
    for q in range(max(len(h)+n,max(j for row in B for j in row)+1)):
        left=sum((-1)**i*row.get(q,0) for i,row in enumerate(B))
        right=sum((-1)**i*comb(n,i)*h[q-i] for i in range(n+1) if 0<=q-i<len(h))
        require(left==right, 'Hilbert numerator')


def totals(B):
    return tuple(sum(row.values()) for row in B)


def skew(g, seed, high=2):
    # Deterministic sparse alternating forms, then g homogeneous columns.
    state=seed
    def draw(m):
        nonlocal state
        state=(48271*state)%2147483647
        return state%m
    rels=[[] for _ in range(5)]
    for i in range(g):
        for a,b in combinations(range(5),2):
            c=draw(3)-1
            if c:
                rels[a].append((c,i,(b,)))
                rels[b].append((-c,i,(a,)))
    for j in range(g):
        rr=[(1,j,(j,)*high)]
        for i in range(g):
            for _ in range(2):
                rr.append(((-1)**draw(2),i,tuple(sorted(draw(5) for _ in range(high)))))
        rels.append(rr)
    return rels


def syzygy(rels):
    coeff=Counter()
    for j,col in enumerate(rels[:5]):
        for a,i,u in col:
            coeff[i,tuple(sorted((j,)+u))]+=a
    require(all(a==0 for a in coeff.values()), 'alternating syzygy')


def hil(d):
    return comb(d+4,4) if d>=0 else 0


def convolution(a,b):
    z=Counter()
    for i,u in a.items():
        for j,v in b.items():
            z[i+j]+=u*v
    return z


def pair_char(a,sign):
    z=convolution(a,a)
    for i,x in a.items():
        z[2*i]+=sign*x
    require(all(x%2==0 for x in z.values()), 'integral pair character')
    return {i:x//2 for i,x in z.items() if x}


def plus(*terms):
    z=Counter()
    for c,v in terms:
        for i,x in v.items():
            z[i]+=c*x
    return {i:x for i,x in z.items() if x}


def cover(p,n):
    # n linear columns among p+5. Delete one of lowest degree.
    l=max(0,n-1)
    q=p+4-l
    H=l+2*q
    C=Counter({0:p,1:-l,2:-q})
    for i in range(2,6):
        r=5-i
        for k in range(r+1):
            C[H-2*r+k]+=(-1)**i*comb(l,k)*comb(q,r-k)*comb(p+i-3,i-2)
    h=[sum(v*hil(j-b) for b,v in C.items()) for j in range(H-4)]
    require(min(h)>0 and h[-1]==comb(p+2,3),'cover end')
    require(all(sum(v*hil(j-b) for b,v in C.items())==0 for j in range(H-4,H+2)),
            'cover terminates')
    return H,h


def ratios(a,b,u,v,w):
    x=Fraction((b-a)*(u-a)*(v-a)*(w-a), b*u*v*w)
    y=Fraction(a*(u-a)*(v-a)*(w-a), b*(u-b)*(v-b)*(w-b))
    return x,y


def integer_row(values):
    from math import gcd
    lcm=1
    for v in values:
        lcm=lcm//gcd(lcm,v.denominator)*v.denominator
    return tuple(int(v*lcm) for v in values)


def tests(p,n,H):
    counts={a:k for a,k in ((1,n),(2,p+5-n)) if k}
    lo=min(counts)+1
    coeff=[]
    extreme={(a,b):ratios(a,b,H-2,H-1,H) for a in counts for b in range(a+1,H-2)}
    for c in range(18):
        delta={a:min(y-c*x for (e,b),(x,y) in extreme.items() if e==a) for a in counts}
        target=c*p+sum(counts[a]*delta[a] for a in counts)
        if target>9:
            return None
        coeff.append((c,delta,target))
    if p>=6:
        raise ValueError('large row range')
    # Normalize each pure inequality by the positive coefficient in slot two.
    # Enumerate all tails here, including when the numerator is negative.
    best=[[None]*(H-2) for _ in coeff]
    for a in counts:
        for b,u,v,w in combinations(range(a+1,H+1),4):
            x,y=ratios(a,b,u,v,w)
            for j,(c,d,t) in enumerate(coeff):
                alpha=(c*x+d[a])/y
                if best[j][b] is None or alpha>best[j][b]:
                    best[j][b]=alpha
    ans=[]
    for row,(_,_,target) in zip(best,coeff):
        integers=integer_row([target]+[a if a is not None else 0 for a in row])
        ans.append((integers[0],integers[1:]))
    return lo,ans


def front(p,n,H,hD,b):
    m=p+5-n
    h=[min(hD[j]-int(j>=(1 if n else 2)),
           p*hil(j)-n*hil(j-1)-m*hil(j-2)+sum(hil(j-x) for x in b))
       for j in range(H-4)]
    if min(h)<0:
        return 1
    A=Counter(b)
    A[0]=p
    A[1]-=n
    A[2]-=m
    det=sum(i*c for i,c in A.items())
    L=pair_char(A,-1)
    U=plus((1,{det-i:u for i,u in L.items()}),(-1,L))
    def h0(i):
        return h[i] if 0<=i<len(h) else 0
    def rhs(i):
        return n*h0(i-1)+m*h0(i-2)
    if U:
        lo=min(min(U),1,det-H-1)
        hi=max(max(U),H+1,det-1)
        for j in range(lo,hi+1):
            val=sum(u*hil(j-i) for i,u in U.items())
            if val>rhs(j)+rhs(det-5-j):
                return 2
    return 3


def certificates():
    stats=[]
    pairs=0
    passed=[]
    for p in range(3,38):
        seen=[0]*4
        for n in range(p+6):
            pairs+=1
            H,hD=cover(p,n)
            data=tests(p,n,H)
            if data is None:
                continue
            passed.append((p,n))
            lo,ineq=data
            before=seen[0]
            for b in multisets(range(lo,H-2),9):
                seen[0]+=1
                if any(sum(row[t] for t in b)<k for k,row in ineq):
                    continue
                res=front(p,n,H,hD,b)
                seen[res]+=1
                require(res!=3,'surviving degree sequence '+str((p,n,b)))
            require(seen[0]-before==comb(H-3-lo+9,9),'multiset count')
        if p<=5:
            stats.append(tuple(seen))
    require(pairs==910 and passed==[(p,n) for p,start,stop in
            ((3,0,7),(4,1,7),(5,1,6)) for n in range(start,stop)],'scalar exclusions')
    print('presentation pairs:',pairs,'->',len(passed))
    print('degree certificates (inspected, negative layer, reflection, left)',stats)
    return stats


def skew_checks():
    b3=({0:3},{1:5,2:3},{2:1,3:1,5:30},{6:45,7:1,8:1},
        {7:18,8:3,9:5},{8:3,10:3})
    b4=({0:4},{1:5,2:4},{2:1,5:4,7:52},{8:100,9:5,10:1},
        {9:50,10:14,11:5},{10:6,11:5,12:4})
    for g,p,seed in [(3,2,2),(3,3,5),(3,0,2),(4,2,27),(4,3,8)]:
        rels=skew(g,seed)
        syzygy(rels)
        M=module(5,p,g,rels,cap=8)
        expected=(3,10,18,21,10,3) if g==3 else (4,15,32,50,60,53,20,4)
        require(M[2]==expected,'alternating layers')
        B=koszul(M)
        require(B==(b3 if g==3 else b4),'alternating table')
        require(totals(B)[1]==g+5,'minimal columns')
        L=sum(M[2])
        t=totals(B)[-1]
        if g==3:
            require(L==65 and L-t==59,'parameter syzygy image')
            if p==2:
                require(5*(L-t+comb(t+1,2))>4*L,'characteristic-two obstruction')
        elif p!=2:
            require(210*(L-t+comb(t,2))>187*L,'four-row syzygy obstruction')
        print('skew',g,p or 'Q',seed,totals(B),flush=True)


def to_matrix(M):
    n,p,h,X=M
    off=[sum(h[:i]) for i in range(len(h)+1)]
    return [[{off[d+1]+i:a for i,a in v.items()} for d,u in enumerate(X)
             for v in u[j]] for j in range(n)]


def tensor_power(M,k,kind):
    n,p,h,_=M
    mats=to_matrix(M)
    ell=sum(h)
    if kind=='tensor':
        require(k==2,'tensor exponent')
        def key(i,j):
            return (i,j),1
        size=ell*ell
    else:
        require(kind in ('symmetric','skew') and k==2,'square specification')
        def key(i,j):
            return (min(i,j),max(i,j)), 1 if i<=j or kind=='symmetric' else -1
        size=ell*(ell+1)//2
    def relations():
        if kind=='skew':
            for i in range(ell):
                yield {(i,i):2}
        for X in mats:
            for i,x in enumerate(X):
                for j,y in enumerate(X):
                    z={}
                    for r,a in x.items():
                        s,t=key(r,j)
                        accum(z,s,t*a,p)
                    for r,a in y.items():
                        s,t=key(i,r)
                        accum(z,s,-t*a,p)
                    yield z
    return size-rank(relations(),p)


def sym_module(n,p,g,rels,k):
    basis=list(multisets(range(g),k))
    num={t:i for i,t in enumerate(basis)}
    new=[[(c,num[tuple(sorted((i,)+u))],w) for c,i,w in r]
         for r in rels for u in multisets(range(g),k-1)]
    return module(n,p,len(basis),new)


def br_length(n,p,g,rels,M):
    # Lambda^{n-1} coker(phi^*) tensor M. Coefficient matrices act on M.
    mats=to_matrix(M)
    m=sum(M[2])
    N=len(rels)
    images=[[] for _ in range(g)]
    for j,r in enumerate(rels):
        for c,i,w in r:
            images[i].append((c,j,w))
    def columns():
        for I in combinations(range(N),n-2):
            for row in images:
                for a in range(m):
                    z={}
                    for c,j,w in row:
                        if j in I:
                            continue
                        ix=tuple(sorted(I+(j,)))
                        v={a:1}
                        for x in w:
                            v=act(mats[x],v,p)
                        for t,b in v.items():
                            accum(z,(ix,t),(-1)**ix.index(j)*b*c,p)
                    yield z
    return comb(N,n-1)*m-rank(columns(),p)


def br_examples():
    out=[]
    for n in (5,6):
        for p in (2,3,0):
            g=2
            R=[[(1,i,(j-i,)) for i in range(g) if 0<=j-i<n] for j in range(n+1)]
            D=module(n,p,g,R)
            require(totals(koszul(D))==(g,n+1)+tuple(comb(n+1,i+1)*(i-1)
                    for i in range(2,n+1)), 'parameter matrix ranks')
            require(all(sum(sym_module(n,p,g,R,j)[2])==sum(D[2])
                        for j in range(1,n)), 'parameter powers')
            r=R+[[(1,0,(1,))]]
            M=module(n,p,g,r)
            b=totals(koszul(M))
            require(b[:2]==(g,g+n),'BR test width')
            require(b=={5:(2,7,15,20,13,3),6:(2,8,26,50,48,22,4)}[n],
                    'BR example totals')
            lengths=[sum(sym_module(n,p,g,r,j)[2]) for j in range(1,n)]
            require(lengths==lengths[::-1],'complementary lengths')
            L,s=lengths[:2]
            require(s<=L and tensor_power(M,2,'symmetric')==s,'symmetric length')
            t=tensor_power(M,2,'tensor')
            q=tensor_power(M,2,'skew')
            require(q==(s if p==2 else t-s),'norm cokernel')
            v=br_length(n,p,g,r,M)
            require((L,v)=={5:(5,85),6:(6,147)}[n],'BR quotient length')
            require(v<=(n+b[2])*L,'BR tensor estimate')
            require(v>=comb(n+1,2)*L,'sufficient tensor length')
            # The linear entries span the maximal ideal. Its quotient has length 1.
            entries={u for col in r for c,i,u in col if value(c,p)}
            require(entries=={(i,) for i in range(n)},'staircase entry ideal')
            test=(g*comb(g+n,n-1),(comb(n+1,2)-1)*L)
            require(test=={5:(70,70),6:(112,120)}[n] and test[0]<=test[1],
                    'strict entry test fails')
            out.append((n,p,L,s,q,v,b))
    print('BR samples (d,characteristic,L,s,q,B,beta)',out)


def kernel_model():
    # Integral polynomial columns for the front complex of the Koszul resolution.
    # An entry is indexed by (target basis vector, monomial).
    idx=range(5)
    X=list(combinations(idx,2))
    Y=list(idx)
    def f(x):
        i,j=x
        return [(1,j,(i,)),(-1,i,(j,))]
    def basis():
        yield [('W',x,y) for x,y in combinations(X,2)]
        yield [('XY',x,y) for x in X for y in Y]+[('A',i,j) for i,j in combinations(Y,2)]
        yield [('XZ',x) for x in X]+[('B',i) for i in Y]+[('T',i,j) for i in Y for j in Y]
        yield [('S',)]+[('YZ',i) for i in Y]+[('ZY',i) for i in Y]
        yield [('Z',)]
    shifts=dict(W=4,XY=3,A=2,XZ=2,B=1,T=2,S=0,YZ=1,ZY=1,Z=0)
    def differential(v):
        t=v[0]
        z={}
        def put(cell,c,m=()):
            accum(z,(cell,tuple(sorted(m))),c,0)
        if t=='W':
            x,y=v[1:]
            for c,i,m in f(y):
                put(('XY',x,i),c,m)
            for c,i,m in f(x):
                put(('XY',y,i),-c,m)
                for a,j,n in f(y):
                    if i!=j:
                        put(('A',min(i,j),max(i,j)),(-1 if i<j else 1)*c*a,m+n)
        elif t=='XY':
            x,y=v[1:]
            put(('XZ',x),-1,(y,))
            for c,i,m in f(x):
                put(('T',i,y),c,m)
        elif t=='A':
            i,j=v[1:]
            put(('B',i),-1,(j,))
            put(('B',j),1,(i,))
            put(('T',i,j),1)
            put(('T',j,i),-1)
        elif t=='XZ':
            for c,i,m in f(v[1]):
                put(('YZ',i),c,m)
        elif t=='B':
            i=v[1]
            put(('S',),-1,(i,))
            put(('YZ',i),1)
            put(('ZY',i),-1)
        elif t=='T':
            i,j=v[1:]
            put(('ZY',j),1,(i,))
            put(('YZ',i),1,(j,))
        elif t=='S':
            put(('Z',),2)
        elif t=='YZ':
            put(('Z',),1,(v[1],))
        elif t=='ZY':
            put(('Z',),-1,(v[1],))
        return z
    B=list(basis())
    diff={v:differential(v) for layer in B for v in layer}
    for j,layer in enumerate(B):
        for v in layer:
            z={}
            for (w,m),c in diff[v].items():
                require(w in B[j+1] and shifts[v[0]]==shifts[w[0]]+len(m),'complex degree')
                for (u,n),a in diff[w].items():
                    accum(z,(u,tuple(sorted(m+n))),a*c,0)
            require(not z,'integral square zero')
    char=Counter()
    for j,layer in enumerate(B):
        for v in layer:
            char[shifts[v[0]]]+=(-1)**j
    A={0:1,1:-5,2:10}
    require(plus((1,char),(-1,pair_char(A,-1)))=={},'complex character')
    for p in (2,3,0):
        groups=[]
        for d in range(6):
            sizes=[sum(hil(d-shifts[v[0]]) for v in layer) for layer in B]
            for i,layer in enumerate(B[:-1]):
                def columns():
                    for v in layer:
                        e=d-shifts[v[0]]
                        if e>=0:
                            for r in multisets(idx,e):
                                yield {(w,tuple(sorted(m+r))):a for (w,m),a in diff[v].items()}
                r=rank(columns(),p)
                sizes[i]-=r
                sizes[i+1]-=r
            require(min(sizes)>=0,'cohomology sign')
            groups.append(tuple(sizes[1:]))
        a=5+int(p==2)
        epsilon=int(p==2)
        require(groups==[(0,0,epsilon,epsilon),(0,0,5,0),(0,0,0,0),(0,0,0,0),
                         (5,0,0,0),(epsilon,0,0,0)], 'Koszul first layers '+str(groups))
        require(sum(x[2] for x in groups)==a,'norm correction')
    print('integral front complex and residue-field strands checked')


def number(poly):
    for j in range(5):
        require(sum(a*(comb(i,j) if i>=j else 0) for i,a in poly.items())==0,
                'order five')
    return -sum(a*comb(i,5) for i,a in poly.items() if i>=5)


def algebra():
    def power(n):
        return {j:(-1)**j*comb(n,j) for j in range(n+1)}
    A={0:1,1:-5,2:10}
    D={3:10,4:-5,5:1}
    require(plus((1,A),(-1,D))==power(5),'Koszul Euler class')
    def chi(a,b):
        return number(plus((1,pair_char(a,-1)),(-1,pair_char(b,-1))))
    require(chi(A,D)==-10,'residue cone')
    for u in range(1,8):
        P={u*j:c for j,c in A.items()}
        Q={u*j:c for j,c in D.items()}
        for b in range(4):
            X=plus((1,P),(b,{3:1}))
            Y=plus((1,Q),(b,{3:1}))
            require(chi(X,Y)==(6+b-16)*u**5,'graded cone')
            require(number(plus((1,convolution(X,A)),(-1,convolution(Y,D))))
                    ==6+b+6*u**5,'cross term')
            require(chi(plus((1,X),(1,A)),plus((1,Y),(1,D)))==
                    (12+b-16)*(1+u**5),'additivity')
    for n in range(5,17):
        for g in range(1,10):
            for w in (n-1,n):
                def term(b,i):
                    if i<=b:
                        return comb(g+w,i)*comb(g+b-i-1,b-i)
                    return comb(g+w,g+i-1)*comb(g+i-b-2,i-b-1)
                for j in range(w+1):
                    require(sum((-1)**i*term(j,i) for i in range(w+2))==0,'strand Euler')
                    for i in range(w+2):
                        require(term(j,i)==term(w-j,w+1-i),'strand reversal')
                require(term(1,2)==comb(g+w,w-1),'BR join')
            require(comb(g+n-1,n-2)>=comb(n,2),'width d minus one')
    c=Fraction(27,16)
    require(Fraction(4,3)-1==c*Fraction(2,3)**4,'stationary point')
    require(Fraction(81,8)+6*c==Fraction(81,4),'minimum')
    require(Fraction(81,4)*Fraction(20,21)**3-5*c>9,'large presentation')
    require(Fraction(7,5)+Fraction(3,5)==2 and
            1+(Fraction(7,5)+Fraction(4,15))/2==Fraction(11,6),'short flags')
    require(sum((comb(i+1,2)-1) for i in (1,2,3))==7,'cube excess')
    require(Fraction(11,6)-Fraction(11,20)==Fraction(77,60)>1,'five-row relaxation')
    require(Fraction(11,6)+Fraction(37,35)-2==Fraction(187,210)<Fraction(34,35),
            'four-row bound')
    for t in range(1,101):
        require(comb(t,2)-t>=-1 and comb(t+1,2)>=t,'socle inequalities')
    for h in range(1,16):
        # Compare the linear length expressions for a cover on a basis
        # (length of V, length of A, symmetric length of A).
        for L,a,s in ((1,0,0),(0,1,0),(0,0,1)):
            require((h-1)*(L+a)-(h*a-s)==(h-1)*L+s-a,'kernel length identity')
    # Mixed integer arithmetic in both tensor coinvariants for a two-generator
    # module over Z/8. S^2 maps onto the skew quotient by negating its first square.
    from itertools import product
    R=[(2,2),(4,0),(0,4)]
    def subgroup(vectors):
        U={(0,0,0)}
        for a in vectors:
            U={tuple((x+t*y)%8 for x,y in zip(b,a)) for t in range(8) for b in U}
        return U
    S=subgroup([(a,b,0) for a,b in R]+[(0,a,b) for a,b in R])
    Q=subgroup([(a,-b,0) for a,b in R]+[(0,a,b) for a,b in R]+[(2,0,0),(0,0,2)])
    require(all(((-a)%8,b,c) in Q for a,b,c in S),'mixed square surjection')
    require(len(S)<=len(Q) and len(list(product(range(8),repeat=3)))==512,'mixed orders')
    print('characters, strands, cubic constants, and mixed square checks complete')


def known_tables():
    expected=[(116402,211,272,0),(349713,48,80,0),(1100308,1,7,0)]
    actual=certificates()
    require(actual==expected,'certificate registry')
    visited,negative,reflected,left=map(sum,zip(*actual))
    counts=(visited,negative+reflected+left,reflected+left,left)
    require(counts==(1566423,619,359,0),'certificate counts')
    print('degree lists (enumerated, pure test passed, nonnegative, left):',
          ' -> '.join(format(k,',') for k in counts))


def controls():
    record=[]
    def must_fail(label,f):
        try:
            f()
        except ValueError as err:
            require(str(err)==label,'incorrect negative control '+label)
            record.append(label)
        else:
            raise RuntimeError('undetected mutation '+label)
    R=skew(3,2)
    R[0]=R[0]+[(1,0,(0,))]
    must_fail('alternating syzygy',lambda:syzygy(R))
    must_fail('unresolved support',lambda:module(5,2,3,skew(3,2)[:5],cap=4))
    must_fail('homogeneous columns',lambda:module(5,3,1,[[(1,0,(1,)),(1,0,(1,2))]]))
    must_fail('commutation',lambda:check_layers(2,3,(1,1,1),
        [[[{0:1}],[{}]],[[{}],[{0:1}]],[[{}],[{}]]]))
    must_fail('Hilbert numerator',lambda:hilbert(5,(1,),({0:1},{1:5},{2:9},{3:10},{4:5},{5:1})))
    must_fail('order five',lambda:number({0:1,1:-4,2:6,3:-4,4:1}))
    k=module(5,2,1,[[(1,0,(i,))] for i in range(5)])
    must_fail('drop diagonal',lambda:require(tensor_power(k,2,'skew')==0,'drop diagonal'))
    # A genuine negative coefficient is needed. The largest tail need not maximize
    # (c*x+delta)/y when the numerator is negative.
    H=14
    c=17
    delta=min(y-c*x for x,y in [ratios(1,t,H-2,H-1,H) for t in range(2,H-2)])
    def alpha(u,v,w):
        x,y=ratios(1,2,u,v,w)
        return (c*x+delta)/y
    must_fail('negative coefficient shortcut',lambda:require(
              max(alpha(*u) for u in combinations(range(3,H+1),3))<=alpha(H-2,H-1,H),
              'negative coefficient shortcut'))
    print('negative controls',len(record),', '.join(record))


def diagonal(M,sign):
    # The quotient by transposition with character sign gives the corresponding
    # eigenspace in odd characteristic. The Koszul basis also changes sign.
    n,p,h,X=M
    require(p!=2 and sign in (1,-1),'signed characteristic')
    L=sum(h)
    mats=to_matrix(M)
    sizes=[]
    for i in range(n+1):
        s=sign*(-1)**i
        pairs=[(a,b) for a in range(L) for b in range(a,L) if a!=b or s==1]
        sizes.append(comb(n,i)*len(pairs))
        if not i:
            continue
        def diff():
            for I in combinations(range(n),i):
                for a,b in pairs:
                    z={}
                    for k,x in enumerate(I):
                        J=I[:k]+I[k+1:]
                        def put(u,v,c):
                            if u!=v or s==-1:
                                accum(z,(J,min(u,v),max(u,v)),c*(-s if u>v else 1),p)
                        for j,c in mats[x][a].items():
                            put(j,b,(-1)**k*c)
                        for j,c in mats[x][b].items():
                            put(a,j,-(-1)**k*c)
                    yield z
        r=rank(diff(),p)
        sizes[i]-=r
        sizes[i-1]-=r
    return sizes


def check_opposite(M):
    n,p,h,X=M
    b=totals(koszul(M))
    L=sum(h)
    u,v=diagonal(M,1),diagonal(M,-1)
    require(sum((-1)**i*(u[i]-v[i]) for i in range(6))==32*L,'diagonal Euler')
    require(u[0]==tensor_power(M,2,'symmetric') and v[0]==tensor_power(M,2,'skew'),
            'diagonal endpoints')
    r=b[1]-b[0]
    rho=b[4]-b[5]
    middle=b[2]-r
    D2=r*L+u[0]+v[0]-u[1]-v[1]
    D3=b[2]*L-D2-u[2]-v[2]
    require(min(D2,D3)>=0,'boundary signs')
    delta=r*L+v[0]-v[1]+v[2]
    rev=rho*L+u[5]-u[4]+u[3]
    # Two forms of one Euler check. Neither computes the section cokernel.
    require(delta+rev==(r+rho+middle-16)*L-D3,'two ends')
    require(v[1]+u[4]-(v[2]+u[3]+D3)==(16-middle)*L+v[0]+u[5],'middle pairing')
    return delta,rev,D3


def opposite_widths():
    # Linear forms in the lengths (L, image of d_3, C_0/z C_0,
    # C_1/z C_1). The last two are strictly positive for w=6,7
    # by the Koszul sequence and Nakayama, as proved in the text.
    L,D,H0,E=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def scale(k,a):
        return tuple(k*x for x in a)
    zero=scale(0,L)
    require(comb(1+4,3)-4>4,'opposite extremal width')
    for w in (5,6,7):
        # e=w-4. H_1 for an empty initial sequence vanishes at w=5.
        H1=sub(H0,scale(-1,E if w>=6 else zero))
        delta=sub(H1,H0)
        forced=sub(scale(5+4+w-16,L),D)
        gap=sub(delta,forced)
        require(gap==(7-w,1,0,int(w>=6)) and min(gap)>=0 and gap[0]+gap[3]>0,
                'positive width contradiction')
    require(4+8==12 and 9+12>20,'opposite lower bound')
    require([(i,20-i) for i in range(9,12)
             if (i!=9 or 20-i>=12) and (20-i!=9 or i>=12)]==[(10,10)],
            'middle equality')

    # Complete intersections lifted by z_j + x_a*x_b. After eliminating z,
    # B has the squarefree basis of k[x_0,...,x_4]/(x_0^2,...,x_4^2).
    # Compare Koszul homology and the action of the final parameter on H_1.
    for p in (2,3,0):
        for e in (1,2,3):
            actions=(3,6,5)[:e]  # bit masks for xy, yz, xz
            def differential(a,i):
                for I in combinations(range(a),i):
                    for m in range(32):
                        yield {(I[:k]+I[k+1:],m|actions[j]):(-1)**k
                               for k,j in enumerate(I) if not m&actions[j]}
            a=e-1
            d1=rank(differential(e,1),p)
            h0=32-d1
            h1=32*e-d1-rank(differential(e,2),p)
            # Nullspace of the first differential: zero columns and differences
            # of columns having the same nonzero image.
            first={}
            cycles=[]
            for j in range(a):
                for m in range(32):
                    key=m|actions[j]
                    if m&actions[j]:
                        cycles.append({((j,),m):1})
                    elif key in first:
                        cycles.append({((j,),m):1,first[key]:-1})
                    else:
                        first[key]=((j,),m)
            last=actions[-1]
            mapped=[{(I,m|last):c for (I,m),c in v.items() if not m&last}
                    for v in cycles]
            excess=len(cycles)-rank(list(differential(a,2))+mapped,p)
            require(h1-h0==excess and (excess>0)==(e>=2),'last Koszul cone')
            require((h0,h1,excess)==((24,24,0),(20,40,20),(16,56,40))[e-1],
                    'squarefree Koszul lengths')
            print('width, field, H0, H1, excess:',4+e,p or 'Q',h0,h1,excess)


def opposite_checks():
    for p in (3,0):
        direct=module(5,p,2,[[(1,i,(j,))] for i in range(2) for j in range(5)])
        require(check_opposite(direct)==(12,12,0),'two residue fields')
        # A length-three cyclic module and the width-four linear parameter
        # matrix for its dual. The latter has kernel k^3 over the quotient.
        M=module(5,p,1,[[(1,0,u)] for u in ((0,0),(0,1),(1,1),(2,),(3,),(4,))])
        g=(1,0,2,3,4)
        D=[[(1 if i==0 else -1,i,(g[j-i],)) for i in (0,1) if 0<=j-i<5]
           for j in range(6)]
        R=[[(1,0,(1,))],[(1,1,(0,))],[(1,0,(0,)),(-1,1,(1,))]]
        R.extend([[(1,i,(j,))] for i in (0,1) for j in (2,3,4)])
        dual=module(5,p,2,R)
        require(dual[2]==(2,1) and module(5,p,2,D)[2]==(2,4),'dual cover layers')
        for col in D:
            w={}
            for a,i,u in col:
                extend(w,path(dual[3],{i:1},u,p),a,p)
            require(not w,'dual cover maps')
        require(check_opposite(M)==(0,9,6) and check_opposite(dual)==(9,0,6),
                'opposite presentations')
        # Independent test at width six. A=(xy,yz) in the squarefree
        # three-variable parameter quotient, with common socle xyz.
        R2=[[(1,0,u)] for u in ((0,0),(1,1),(2,2),(3,),(4,),(0,1),(1,2))]
        V=module(5,p,1,R2)
        A=(5,p,(2,1),[[[{}, {0:1}],[{},{}],[{0:1},{}],[{},{}],[{},{}]],
                       [[{}] for _ in range(5)]])
        check_layers(*A)
        s=tensor_power(A,2,'symmetric')
        require(check_opposite(V)[0]==sum(V[2])+s-3==sum(V[2])==5,'width six')
        for w,L,t in [(8,2,4),(7,3,3)]:
            require((w-5)*L+comb(t+1,2)-t==(12 if t==4 else 9),'cover kernel')
    for i in range(4):
        j=4-i
        if j<=3:
            require((-1)**i==(-1)**j and (-1)**(i*j)==-(-1)**((3-i)*(3-j)),
                    'swap in degree four')
    for length in (3,5):
        for i in range(length+1):
            for j in range(length+1):
                # Ordinary transposition versus homological reversal.
                if j<length:
                    require((-1)**(j+1+i)==(-1)**(j+length-i),
                            'second differential sign')
                require((-1)**(i*j+i)==-(-1)**((length-i)*(length-j)+j),
                        'interchange under reversal')
    print('signed diagonal, opposite presentations and kernel lengths checked')


if __name__=='__main__':
    algebra()
    kernel_model()
    controls()
    opposite_checks()
    opposite_widths()
    known_tables()
    br_examples()
    skew_checks()
    print('PASS')
