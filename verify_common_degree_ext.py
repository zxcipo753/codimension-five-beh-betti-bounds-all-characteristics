"""Deterministic mixed-degree, graded-square, and cohomological checks.
Sparse linear algebra, Koszul, and monad routines parallel verify_codim5_core.py.
All grading in the search is normalized to least generator degree zero.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, prod


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def add(row, i, x, p=0):
    y = row.get(i, 0) + x
    if p:
        y %= p
    if y:
        row[i] = y
    elif i in row:
        del row[i]


def axpy(dst, a, src, p):
    for i, x in src.items():
        add(dst, i, a*x, p)


def reduce_row(row, pivots, p):
    rem = {}
    while row:
        i = max(row)
        a = row[i]
        if i in pivots:
            axpy(row, -a, pivots[i], p)
        else:
            rem[i] = row.pop(i)
    return rem


def echelon(rows, p=0):
    basis = {}
    for v in rows:
        r = dict(v)
        if p:
            r = {i: x % p for i, x in r.items() if x % p}
        else:
            r = {i: Q(x) for i, x in r.items() if x}
        while r:
            i = max(r)
            if i not in basis:
                s = pow(r[i], -1, p) if p else Q(1, r[i])
                basis[i] = {j: a*s % p if p else a*s for j, a in r.items()}
                break
            axpy(r, -r[i], basis[i], p)
    return basis


def rank(rows, p=0):
    return len(echelon(rows, p))


def mul(v, mat, p):
    out = {}
    for i, a in v.items():
        axpy(out, a, mat[i], p)
    return out


def prime_field(p):
    need(isinstance(p, int) and (p == 0 or (p > 1 and
         all(p % j for j in range(2, p) if j*j <= p))), 'field characteristic')


def mono(c, d):
    return combinations_with_replacement(range(c), d)


def times(u, v):
    return tuple(sorted(u+v))


def checkmod(M):
    c, p, h, X = M
    prime_field(p)
    need(c >= 2 and h and all(type(a) is int and a > 0 for a in h), 'graded dimensions')
    need(len(h) == len(X), 'missing action layer')
    for d, mats in enumerate(X):
        need(len(mats) == c, 'wrong variable count')
        out = h[d+1] if d+1 < len(h) else 0
        for mat in mats:
            need(len(mat) == h[d], 'matrix width')
            for v in mat:
                need(all(0 <= i < out for i in v), 'matrix height')
        if out:
            for i, j in combinations(range(c), 2):
                for v, w in zip(mats[i], mats[j]):
                    need(mul(v, X[d+1][j], p) == mul(w, X[d+1][i], p), 'noncommuting actions')
    return M


def quotient(c, p, n, rel, cap, shifts=None):
    """Generators of specified shifts. A relation is a list of (coefficient,generator,sorted monomial)."""
    prime_field(p)
    need(n > 0, 'no generators')
    shifts = (0,)*n if shifts is None else shifts
    need(len(shifts)==n and min(shifts)==0, 'generator shifts')
    by = defaultdict(list)
    for rr in rel:
        need(bool(rr), 'empty relation')
        d = len(rr[0][2])+shifts[rr[0][1]]
        for _, i, u in rr:
            need(0 <= i < n, 'bad generator')
            need(len(u)+shifts[i] == d and len(u)>0, 'inhomogeneous relation')
            need(tuple(sorted(u)) == u and all(0 <= x < c for x in u), 'bad monomial')
        by[d].append(rr)
    h, X, previous = [], [], []
    for d in range(cap+1):
        cells = [(i, u) for i in range(n) if d>=shifts[i] for u in mono(c, d-shifts[i])]
        pos = {x: i for i, x in enumerate(cells)}

        def multiples():
            for k in range(1, d+1):
                for r in by.get(k, ()):
                    for w in mono(c, d-k):
                        v = {}
                        for a, i, u in r:
                            add(v, pos[i, times(u, w)], a, p)
                        yield v
        piv = echelon(multiples(), p)
        std = [u for i, u in enumerate(cells) if i not in piv]
        idx = {pos[u]: j for j, u in enumerate(std)}
        if previous:
            layer = []
            for x in range(c):
                C = []
                for i, u in previous:
                    v = reduce_row({pos[i, times(u, (x,))]: 1}, piv, p)
                    C.append({idx[j]: a for j, a in v.items()})
                layer.append(C)
            X.append(layer)
        if not std:
            need(d>max(shifts), 'premature cutoff')
            return checkmod((c, p, tuple(h), X))
        previous = std
        h.append(len(std))
    raise RuntimeError('no zero layer by cutoff')


def mon_ideal(c, p, generators):
    need(all(any(u == (x,)*len(u) and u for u in generators) for x in range(c)),
         'missing pure power')
    cap = 1+sum(min(len(u) for u in generators if u == (x,)*len(u))-1 for x in range(c))
    return quotient(c, p, 1, [[(1, 0, u)] for u in generators], cap)


def direct_sum(M, N):
    c, p, h, X = M
    need(M[:2] == N[:2] and len(h) == len(N[2]), 'incompatible sums')
    Y = N[3]
    Z = []
    for d in range(len(h)):
        off = h[d+1] if d+1 < len(h) else 0
        Z.append([X[d][i]+[{a+off: b for a, b in col.items()} for col in Y[d][i]]
                  for i in range(c)])
    return checkmod((c, p, tuple(x+y for x, y in zip(h, N[2])), Z))


def dual(M):
    c, p, h, X = M
    Y = []
    for d in reversed(range(1, len(h))):
        layer = []
        for mat in X[d-1]:
            C = [{} for _ in range(h[d])]
            for i, col in enumerate(mat):
                for j, a in col.items():
                    C[j][i] = a
            layer.append(C)
        Y.append(layer)
    Y.append([[{} for _ in range(h[0])] for _ in range(c)])
    return checkmod((c, p, h[::-1], Y))


def differential(mats, i):
    c = len(mats)
    for J in combinations(range(c), i):
        for k in range(len(mats[0])):
            col = {}
            for j, x in enumerate(J):
                for a, b in mats[x][k].items():
                    col[J[:j]+J[j+1:], a] = (-1)**j*b
            yield col


def table(M):
    c, p, h, X = M
    B = [Counter() for _ in range(c+1)]
    for i in range(c+1):
        for d, a in enumerate(h):
            B[i][i+d] = comb(c, i)*a
    for i in range(1, c+1):
        for d in range(len(h)-1):
            r = rank(differential(X[d], i), p)
            B[i][d+i] -= r
            B[i-1][d+i] -= r
    need(all(min(a.values())>=0 for a in B), 'Koszul rank defect')
    return tuple(dict(+v) for v in B)


def total(B):
    return tuple(sum(v.values()) for v in B)


def ranks(b):
    r = [0]
    for a in b:
        r.append(a-r[-1])
    need(r[-1] == 0, 'Euler')
    need(min(r[1:-1]) > 0, 'rank positivity')
    return tuple(r[1:-1])


def hk(B):
    need(all(v and all(type(j) is int and type(a) is int and a > 0
                          for j, a in v.items()) for v in B), 'integral cells')
    b = total(B)
    r = ranks(b)
    for k in range(1, len(B)-1):
        need(sum((-1)**i*a*j**k for i, v in enumerate(B) for j, a in v.items()) == 0,
             'moment '+str(k))
    return r


def pure(d):
    need(len(d) >= 2 and all(y > x for x, y in zip(d, d[1:])), 'strict degrees')
    w = [prod(abs(i-j) for j in d if i != j) for i in d]
    l = 1
    for i in w:
        l = l*i//gcd(l, i)
    return tuple({i: l//a} for i, a in zip(d, w))


def linear_comb(parts):
    c = len(parts[0][1])
    rows = [Counter() for _ in range(c)]
    for coef, B in parts:
        need(coef > 0 and len(B) == c, 'positive combination')
        for i, v in enumerate(B):
            for j, a in v.items():
                rows[i][j] += coef*a
    need(all(Q(a).denominator == 1 for v in rows for a in v.values()), 'fractional diagram')
    return tuple({j: int(a) for j, a in v.items()} for v in rows)


def polynomial(B):
    P = Counter()
    for i, v in enumerate(B):
        for j, a in v.items():
            P[j] += (-1)**i*a
    return {j: a for j, a in P.items() if a}


def hilb_check(B, h):
    P = Counter()
    c = len(B)-1
    for i, a in enumerate(h):
        for j in range(c+1):
            P[i+j] += (-1)**j*comb(c, j)*a
    need({j: a for j, a in P.items() if a} == polynomial(B), 'Hilbert numerator')


def compact(B):
    return ' | '.join(' '.join(str(a)+'@'+str(j) for j, a in sorted(row.items())) for row in B)


def hm(p):
    # Two cyclic families of two-vectors. Contract three-forms by each family.
    rel = []
    for k in (1, 2):
        for J in combinations(range(5), 3):
            row = []
            for i in range(5):
                x, y = (i+k) % 5, (i-k) % 5
                if x in J and y in J:
                    z = next(t for t in J if t != x and t != y)
                    s = (-1)**sum(a > b for a, b in combinations((x, y, z), 2))
                    row.append((s, i, (z,)))
            if row:
                rel.append(row)
    return quotient(5, p, 5, rel, 7)


def tango(c, p):
    # Wronskian map from wedge square of the coefficient space.
    need(p == 0 or p >= c, 'Wronskian characteristic')
    pairs = list(combinations(range(c), 2))
    piv = {}
    free = {}
    for pair in pairs:
        if sum(pair) in piv:
            free[pair] = len(free)
        else:
            piv[sum(pair)] = pair
    rel = []
    for J in combinations(range(c), 3):
        v = []
        for k, x in enumerate(J):
            e = J[:k]+J[k+1:]
            if e in free:
                v.append(((-1)**k, free[e], (x,)))
            else:
                for f, a in free.items():
                    if sum(f) == sum(e):
                        v.append((-(-1)**k*Q(f[1]-f[0], e[1]-e[0]), a, (x,)))
        if v:
            if p:
                v = [(Q(b).numerator*pow(Q(b).denominator, -1, p) % p, a, m) for b, a, m in v]
            rel.append(v)
    return quotient(c, p, len(free), rel, 6)


def diag(M, sector=0, limit=5):
    """Homology of differences on M tensor_k M. Sector +1 or -1 includes Koszul sign."""
    c, p, h, X = M
    need(sector in (-1, 0, 1) and not (sector and p == 2), 'invalid eigenspace')
    ix = [(d, i) for d, n in enumerate(h) for i in range(n)]
    vec = []
    for x in range(c):
        vec.append({a: {(a[0]+1, j): b for j, b in X[a[0]][x][a[1]].items()} for a in ix})
    H = []
    b = []
    for i in range(min(limit,c)+1):
        s = sector*(-1)**i
        cells = [(a, b0) for a in ix for b0 in ix if not s or a < b0 or (a == b0 and s == 1)]
        n = comb(c, i)*len(cells)
        H.append(n)
        if not i:
            continue

        def columns():
            for J in combinations(range(c), i):
                for a, b0 in cells:
                    v = {}
                    for t, j in enumerate(J):
                        K = J[:t]+J[t+1:]
                        for u, w, f in ((a, b0, 1), (b0, a, -1)):
                            for r, d in vec[j][u].items():
                                x, y = (r, w) if f == 1 else (w, r)
                                val = (-1)**t*f*d
                                if s and x > y:
                                    x, y = y, x
                                    val *= -s
                                if s == 1 and x == y:
                                    continue
                                add(v, (K, x, y), val, p)
                    yield v
        b.append(rank(columns(), p))
        H[-1] -= b[-1]
        H[-2] -= b[-1]
    need(min(H) >= 0, 'negative homology')
    return tuple(H)


def balanced(M, exterior):
    c, p, h, X = M
    ix = [(d, i) for d, n in enumerate(h) for i in range(n)]

    def rels():
        for x in range(c):
            for i, u in enumerate(ix):
                for v in ix[i:]:
                    # In the alternating quotient the diagonal relation contributes twice
                    # the same wedge. In characteristic two include all mixed pairs as usual.
                    col = {}
                    for a, b, f in ((u, v, 1), (v, u, -1)):
                        for l, coef in X[a[0]][x][a[1]].items():
                            y = (a[0]+1, l)
                            i1, i2 = (y, b) if f == 1 else (b, y)
                            if exterior and i1 == i2:
                                continue
                            z = f*coef
                            if i1 > i2:
                                i1, i2 = i2, i1
                                if exterior:
                                    z = -z
                            add(col, (i1, i2), z, p)
                    yield col
    return comb(len(ix)+(0 if exterior else 1), 2)-rank(rels(), p)


def euler(v):
    return sum((-1)**j*x for j, x in enumerate(v))


def tor_audit(M, B):
    c, p, h, _ = M
    L = sum(h)
    if p != 2:
        s, w = diag(M, 1), diag(M, -1)
        T = tuple(u+v for u, v in zip(s, w))
        need(euler(s) == (1 << (c-1))*L == -euler(w), 'signed Adams')
        need(w[0] == balanced(M, True) and s[0] == balanced(M, False), 'balanced powers')
        if c == 5:
            r = ranks(total(B))[2]
            image = r*L-euler(T[:3])
            h2 = image+w[2]+s[3]
            need(image >= 0 and w[1]+s[4]-h2 == (16-r)*L+w[0]+s[5], 'middle square')
            need(s[5] == balanced(dual(M), True), 'dual alternating square')
            need(h2 >= 0, 'middle dimension')
            if total(B)[0] == 1:
                need(w[1] == T[1] and w[0] == 0, 'cyclic conormal')
        if L <= 7:
            need(T == diag(M), 'sector sum')
    else:
        T = diag(M)
    need(euler(T) == 0 and all(t <= b*L for t, b in zip(T, total(B))), 'self Tor sizes')
    if total(B)[0] == 1 and total(B)[1] == c+1:
        e = (c+1)*L-T[1]
        need(T[0] == L and comb(c, 2)*L-e <= T[2] <= total(B)[2]*L-e, 'Koszul comparison')
    return T


def convolution(f, g):
    h = Counter()
    for i, a in f.items():
        for j, b in g.items():
            h[i+j] += a*b
    return {j: a for j, a in h.items() if a}


def minus(a, b):
    x = Counter(a)
    x.subtract(b)
    return {j: z for j, z in x.items() if z}


def adams(a, k):
    need(type(k) is int and k > 0, 'Adams exponent')
    return {j*k: x for j, x in a.items()}


def lam(a):
    top = minus(convolution(a, a), adams(a, 2))
    need(all(z % 2 == 0 for z in top.values()), 'exterior parity')
    return {j: z//2 for j, z in top.items()}


def local_length(f, c):
    for k in range(c):
        need(sum(x*j**k for j, x in f.items()) == 0, 'nonfinite numerator')
    return sum(x*(-1)**c*comb(j, c) for j, x in f.items())


def chern(a, d):
    # Chern roots of S(-j) are -j times the hyperplane class.
    C = [1]
    for k in range(1, d+1):
        x = -sum(C[k-i]*sum(m*j**i for j, m in a.items()) for i in range(1, k+1))
        need(x % k == 0, 'Chern integrality')
        C.append(x//k)
    return tuple(C)


def pfaff(seed, p):
    # Maximal Pfaffians of a 5 by 5 alternating matrix of linear forms in x,y,z.
    h = {}
    for i, j in combinations(range(5), 2):
        v = []
        for _ in range(3):
            seed = (seed*48271) % 2147483647
            v.append(seed % 5-2)
        h[i, j] = v
    rel = []
    for a, b, c, d in combinations(range(5), 4):
        z = {}
        for s, f, g in [(1, (a, b), (c, d)), (-1, (a, c), (b, d)), (1, (a, d), (b, c))]:
            for i, x in enumerate(h[f]):
                for j, y in enumerate(h[g]):
                    add(z, tuple(sorted((i, j))), x*y*s, p)
        rel.append([(x, 0, e) for e, x in z.items()])
    rel.extend([[(1, 0, (i,))] for i in (3, 4)])
    return quotient(5, p, 1, rel, 4)


def compressed(c, p):
    rel = [[(1, 0, (i, j))] for i, j in combinations(range(c), 2)]
    rel.extend([[(1, 0, (0, 0)), (-1, 0, (i, i))] for i in range(1, c)])
    return quotient(c, p, 1, rel, 4)


def h_from(B):
    c = len(B)-1
    f = polynomial(B)
    return tuple(sum(x*comb(c-1+i-j, c-1) for j, x in f.items() if j <= i)
                 for i in range(max(f)-c+1))


def gen_chern(B):
    v = polynomial(B[:3])
    b = min(B[2])
    C = chern({b-j: a for j, a in v.items()}, 4)
    need(all(x >= 0 for x in C), 'generated Chern sign')
    return C


def short_complex(first, second, dim, p):
    need(len(second) == dim, 'middle dimension')
    need(not any(mul(col, second, p) for col in first), 'd squared')
    need(rank(first, p)+rank(second, p) == dim, 'middle exactness')


def bgg(M):
    c, p, h, X = M
    for d in range(len(h)-2):
        for x, y in combinations(range(c), 2):
            for u in range(h[d]):
                z = mul(X[d][x][u], X[d+1][y], p)
                axpy(z, -1, mul(X[d][y][u], X[d+1][x], p), p)
                need(not z, 'exterior differential')


def wedge4(a, b):
    if set(a).intersection(b):
        return {}
    s = (-1)**sum(i > j for i in a for j in b)
    return {times(a, b): s}


def isotropic(rows):
    for a, b in rows:
        for x, y in rows:
            need(wedge4(a, y) == wedge4(b, x), 'monad isotropy')


def hm_rows():
    return [(((i+1) % 5, (i-1) % 5), ((i+2) % 5, (i-2) % 5)) for i in range(5)]



def plus(*args):
    a = Counter()
    for b in args:
        a.update(b)
    return {i:v for i,v in a.items() if v}


def scaled(a, k):
    return {i:v*k for i,v in a.items() if v*k}


def flip(a, j=0):
    return {j-i:v for i,v in a.items()}


def product(*args):
    f={0:1}
    for a in args:
        f=convolution(f,a)
    return f


P={i:(-1)**i*comb(5,i) for i in range(6)}
W={i:comb(5,i) for i in range(6)}
MIX=({0:2},{1:2,8:5},{9:2,10:1,12:3,14:3},{18:3,20:3,22:1,23:2},{24:5,31:2},{32:2})


def graded_test(B,h):
    # Two forms of the graded necessary condition.
    m=dict(enumerate(h))
    A,D=polynomial(B[:3]),polynomial(B[3:])
    need(minus(A,D)==product(P,m),'front minus back')
    gap=minus(product(W,adams(m,2)),product(plus(A,D),m))
    need(all(x%2==0 for x in gap.values()),'odd difference')
    gap={i:v//2 for i,v in gap.items()}
    need(product(P,gap)==minus(lam(D),lam(A)),'graded lambda sign')
    err=minus(gap,product(plus(B[1],B[4]),m))
    need(scaled(err,2)==minus(product(W,adams(m,2)),product(plus(*B),m)),'graded bound equivalence')
    return err


def graded_ok(B,h):
    need(max(graded_test(B,h).values(),default=0)<=0,'graded doubling obstruction')


def reverse_check(M,B):
    b=table(dual(M))
    need(b==tuple(flip(a,len(M[2])+4) for a in B[::-1]),'Koszul dual')
    return b


def audit(M):
    c,p,h,X=M
    need(c==5,'dimension')
    checkmod(M)
    B=table(M)
    r=hk(B)
    hilb_check(B,h)
    graded_ok(B,h)
    gen_chern(B)
    need(min(r[1],r[3])>=4 and r[2]>=4,'basic ranks')
    return B


def toe(p,n,k,d,lo,shifts,seed):
    # First n+4 columns include a triangular submatrix at every projective point.
    a=[lo]*(n+k-1)+[d]*(6-k)
    R=[]
    for j,t in enumerate(a[:-1]):
        R.append([(1,i,(j-i,)*(t-shifts[i])) for i in range(n) if 0<=j-i<5])
    extra=[]
    for i in range(n):
        for _ in range(2):
            m=[]
            for _ in range(d-shifts[i]):
                seed=(48271*seed)%2147483647
                m.append(seed%5)
            extra.append((1 if p==2 or seed%2 else -1,i,tuple(sorted(m))))
    return R+[extra]


def sample(p,n,k,d,lo,g,seed):
    R=toe(p,n,k,d,lo,g,seed)
    return quotient(5,p,n,R,(n+4)*d+1,g)


def dense(p,n,k,seed):
    cols=[]
    for t in [1]*(n+k-1)+[2]*(6-k):
        row=[]
        for i in range(n):
            for u in mono(5,t):
                seed=seed*48271%2147483647
                x=seed%p if p else seed%3-1
                if x:
                    row.append((x,i,u))
        cols.append(row)
    return cols


def rank_witness(R,p,n,x):
    need(p>0 and len(x)==5 and any(t%p for t in x),'invalid point')
    cols=[]
    for col in R:
        val={}
        for a,i,m in col:
            add(val,i,a*prod(x[j] for j in m),p)
        cols.append(val)
    need(rank(cols,p)<n,'no rank drop')


def symmetric_example(p):
    def elementary(d):
        return {m:1 for m in combinations(range(5),d)}
    def sq(z):
        out={}
        for m in z:
            for n in z:
                add(out,times(m,n),z[m]*z[n],p)
        return out
    f=sq(elementary(1))
    if p==2:
        g=sq(elementary(2))
        axpy(g,1,elementary(4),p)
    else:
        g=elementary(p or 2)
    R=[[(1,0,(i,i)),(1,1,(i,))] for i in range(5)]
    R.extend([[(x,0,m) for m,x in f.items()],[(x,1,m) for m,x in g.items()]])
    return quotient(5,p,2,R,10,(0,1))


def linked(p):
    return mon_ideal(5,p,[(i,i) for i in range(5)]+[tuple(range(5))])


def residue_tails():
    classes={2:[([1,1],1),([2],1)],
             3:[([1,1,1],1),([2,1],3),([3],2)],
             4:[([1,1,1,1],1),([2,1,1],6),([2,2],3),([3,1],8),([4],6)]}
    for j,parts in classes.items():
        length=2*j-3
        H=[0]*length
        for cycles,m in parts:
            a=pmul(*([[1]+[0]*(k-1)+[(-1)**(k-1)] for k in cycles]*5),
                   [(-1)**i*comb(i+4,4) for i in range(length)])
            H=[x+y*m*(-1)**(j-len(cycles)) for x,y in zip(H,a)]
        signed=[Q(x,sum(m for _,m in parts)) for x in H]
        need(signed=={2:[0],3:[0,0,15],4:[0,0,0,35,45]}[j],'residue sign multiplicities')
        need(2*euler(signed)-power_coeff(6,j,True)==(30 if j==3 else 10),
             'residue power Euler')
        print('residue tail',j,[int(x) for x in signed],int(euler(signed)))


DROP={(2, 2, 3, 11): (0, 0, 1, 1, 1), (2, 2, 3, 31): (1, 1, 1, 1, 1), (2, 2, 4, 11): (0, 1, 1, 1, 0), (2, 3, 2, 11): (1, 1, 1, 0, 1), (2, 3, 2, 31): (0, 0, 0, 1, 1), (2, 3, 3, 11): (1, 0, 1, 1, 1), (2, 3, 4, 31): (0, 0, 0, 1, 0), (3, 2, 2, 31): (0, 1, 2, 2, 1), (3, 2, 3, 11): (1, 0, 1, 2, 0), (3, 3, 2, 11): (1, 1, 0, 0, 2), (5, 2, 2, 11): (1, 1, 4, 1, 4)}


def scan():
    count=Counter()
    stats={}
    for p in (2,3,5,0):
        records=[]
        for n in (2,3):
            jobs=[(k,2,1,(0,)*n,seed) for k in (1,2,3,4) for seed in (19,31,77)]
            jobs.extend((k,3,1,(0,)*n,11) for k in (3,4))
            jobs.extend((k,3,2,(0,)*(n-1)+(1,),41) for k in (3,4))
            jobs.extend((k,2,2,(0,)*(n-1)+(1,),seed) for k in (1,) for seed in (11,23))
            if n==2:
                jobs.extend([(4,4,1,(0,0),71),(2,3,1,(0,0),31),(4,4,3,(0,2),11)])
            for k,d,lo,g,seed in jobs:
                M=sample(p,n,k,d,lo,g,seed)
                B=audit(M)
                b=total(B)
                count[p,n,'all']+=1
                if b[:2]==(n,n+5):
                    count[p,n,'width']+=1
                    if max(g):
                        count[p,n,'shift']+=1
                    records.append((b[2],ranks(b)[2],n,compact(B),M[2]))
                else:
                    count[p,n,'redundant']+=1
                if b[2]<=10 or ranks(b)[2]<=6:
                    print('near',p,n,k,d,lo,g,seed,compact(B))
            for k in (2,3,4):
                if p==0 and k!=4:
                    continue
                for seed in ((11,31) if p else (41,)):
                    R=dense(p,n,k,seed)
                    try:
                        M=quotient(5,p,n,R,5)
                    except RuntimeError as ex:
                        if str(ex)!='no zero layer by cutoff':
                            raise
                        rank_witness(R,p,n,DROP[p,n,k,seed])
                        count[p,n,'projective drop']+=1
                        continue
                    B=audit(M)
                    b=total(B)
                    count[p,n,'dense']+=1
                    if b[:2]==(n,n+5):
                        records.append((b[2],ranks(b)[2],n,compact(B),M[2]))
                    else:
                        count[p,n,'dense redundant']+=1
            rows=[r for r in records if r[2]==n]
            stats[p,n]=len(rows),min(rows)[:2],max(x[0] for x in rows)
            print('scan',p,n,stats[p,n],min(rows)[3:])
        need(min(a for a,*_ in records)>9,'small presentation')
    print('search counts',sorted(count.items()))
    return stats

def hs(xs,degree):
    poly=[1]+[0]*degree
    for x in xs:
        for j in range(1,degree+1):
            poly[j]+=poly[j-1]*x
    return poly[degree]


def moment(xs,d=18):
    return prod(xs)*hs(xs,d)


def evalpoly(a,x):
    y=0
    for f in a[::-1]:
        y=y*x+f
    return y


def pmul(*args):
    out=[1]
    for a in args:
        b=[0]*(len(out)+len(a)-1)
        for i,x in enumerate(out):
            for j,y in enumerate(a):
                b[i+j]+=x*y
        out=b
    return out


def psub(a,b):
    s=[(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]
    while s and s[-1]==0:
        s.pop()
    return s


def positive(a):
    need(min(a)>0,'coefficient positivity')


def uniform_bound():
    # p = X+6.
    n,h,v=[6,1],[10,1],[9,1]
    D=pmul(n,h,h,h)
    V=psub(pmul([11,1],v,v,v),D)
    W0=psub(pmul(v,V),D)
    for a in (V,W0,psub(pmul([3],D),W0),psub(pmul(V,V,V,V),pmul([9],W0,W0,W0))):
        positive(a)
    need(V==[2019,602,60,2] and W0==[12171,4637,662,42,1],'asymptotic coefficients')


def threshold(p,T):
    z=Q(p+5,p)*(1-Q(1,T))**3-1
    need(1<(T-1)*z<4,'threshold interval')
    i=1+Q(1,z)
    val=p*z*(T*Q(1,T-i))**3
    need(val>9,'threshold ratio')
    return val,moment([1,i,T,T,T])


def cover(a,g):
    need(list(a)==sorted(a) and len(a)==len(g)+5 and min(a)>max(g),'cover data')
    t=sum(a[1:])-sum(g)
    b=[Counter(g),Counter(a[1:])]
    for i in range(2,6):
        b.append(Counter(sum(c)-sum(g)-sum(h) for c in combinations(a[1:],len(g)+i-1)
                         for h in combinations_with_replacement(g,i-2)))
    need(max(b[5])==t-3*min(g),'cover top')
    hk(b)
    return b


def upper(B,s=18):
    return -sum((-1)**j*w*x**(5+s) for j,f in enumerate(B) for x,w in f.items())


def compare_moment(val,cap):
    need(val>cap,'moment gap')


def moment_audit():
    uniform_bound()
    for n,t in ((2,5122),(3,6416),(4,7663),(5,8886)):
        A,B=threshold(n,Q(t,1000))
        cap=moment([1,n+1,n+2,n+3,n+4])
        need(n*cap==upper(cover([1]*(n+5),[0]*n)),'cover moment')
        print('threshold',n,t,'ppm floors',int(10**6*A),int(10**6*B*Q(1,cap)))
        if n>=3:
            compare_moment(B,cap)
            g=[0]*(n-1)+[1]
            a=[10001]*(n+4)+[10002]
            compare_moment(n*10000**23*B,upper(cover(a,g)))
        else:
            need(B<cap,'two-generator limitation')
    need(max(cover([1,1,8,8,8,8,8],[0,0])[5])==41,'mixed cover')
    for d in [(0,1,2,3,4,5),(0,2,7,8,11,14),(0,5,11,21,27,32)]:
        B=pure(d)
        for s in (0,1,2,18):
            need(upper(B,s)==total(B)[0]*moment(d[1:],s),'divided differences')


def schur(c):
    a,b,d,e=c[1:]
    return (a,b,a*a-b,d,a*b-d,a**3-2*a*b+d,
            e,a*d-e,b*b-a*d,a*a*b-b*b-a*d+e,a**4-3*a*a*b+b*b+2*a*d-e)


def fusion(B):
    r=[dict(a) for a in B]
    pieces=[]
    while all(r):
        d=tuple(min(v) for v in r)
        D=pure(d)
        x=min(Q(v[j],w[j]) for v,w,j in zip(r,D,d))
        pieces.append((x,D))
        for v,w,j in zip(r,D,d):
            add(v,j,-x*w[j])
    need(not any(r) and linear_comb(pieces)==B,'pure decomposition')
    return len(pieces)


def exclude(B):
    h=h_from(B)
    err=graded_test(B,h)
    return tuple((i,err[i]) for i in sorted(err) if err[i]>0)


def mixed():
    need(hk(MIX)==(2,5,4,5,2) and sum(h_from(MIX))==7652,'old table')
    need(fusion(MIX)==9,'nine summands')
    C=gen_chern(MIX)
    need(C==(1,28,326,1820,417) and min(schur(C))>0,'mixed Schur')
    raw=polynomial(MIX[:3])
    for j,x in zip((10,12,14,16),(-1104,-2784,-3408,-3552)):
        need(chern({j-d:v for d,v in raw.items()},4)[4]==x,'shifted c4')
    need(exclude(MIX)==tuple(zip(range(25,35),(82,321,537,702,792,792,702,537,321,82))),'ten violations')
    print('mixed Schur',schur(C),'positive half-defects',exclude(MIX))
    # Scalar control for the failure of sufficiency.
    f=({0:2},{1:3,3:1,5:1,6:2},{3:1,5:1,6:2,7:5})
    B=f+tuple(flip(z,16) for z in reversed(f))
    need(hk(B)==(2,5,4,5,2) and not exclude(B),'scalar survivor')
    print('scalar survivor',compact(B),gen_chern(B),'rays',fusion(B))

    need(chern({5-i:j for i,j in polynomial(f).items()},4)[4]==-80,'one low column')
    f=({0:2},{1:3,3:1,5:1,7:2},{3:1,4:1,6:1,8:6})
    B=f+tuple(flip(v,18) for v in reversed(f))
    h=h_from(B)
    A=polynomial(f)
    m=dict(enumerate(h))
    s=graded_test(B,h)
    need(hk(B)==(2,5,4,5,2) and sum(h)==368 and fusion(B)==13,'second scalar example')
    need(min(schur(gen_chern(B)))>0 and chern({4-j:v for j,v in A.items()},4)[4]==510,
         'filtered scalar signs')
    L=minus(flip(lam(A),36),lam(A))
    bound=product(f[1],m)
    need(max(s.values())==-1 and L==product(P,plus(s,bound,flip(bound,31))),
         'front and total tests')
    hcap=h_from(cover([1,1,1,3,5,7,7],[0,0]))
    need(len(hcap)>=len(h) and all(x<=y for x,y in zip(h,hcap)),'scalar cover check')
    print('both graded tests survive',compact(B),h)


def exact_div(a,k):
    need(k>0 and all(x%k==0 for x in a.values()),'Newton denominator')
    return {j:x//k for j,x in a.items()}


def powers(a,n,ext):
    L=[{0:1}]
    for k in range(1,n+1):
        L.append(exact_div(plus(*(scaled(product(adams(a,i),L[k-i]),(-1)**(i-1) if ext else 1)
                                  for i in range(1,k+1))),k))
    return L


def value_at_one(a):
    need(all(sum(x*j**k for j,x in a.items())==0 for k in range(5)),'pole')
    return -sum(x*j**5 for j,x in a.items())//120


def power_coeff(r,j,ext):
    return sum(((-1)**(s-1)*comb(r,j-s) if ext else comb(r+j-s-1,j-s))*s**4
               for s in range(1,j+1))


def ops(a):
    e=powers(a,4,True)
    s=powers(a,3,False)
    hook=minus(product(a,e[2]),e[3])
    need(hook==minus(product(a,s[2]),s[3]),'hook decomposition')
    need(plus(s[3],e[3],scaled(hook,-1))==adams(a,3),'cubic character')
    return e[2],s[2],e[3],s[3],hook,e[4],lam(e[2])


def expect_sign(r,j,ext,x):
    need(power_coeff(r,j,ext)==x,'wrong operation coefficient')


def compare_ops(A,D,L):
    r=sum(A.values())
    e2,s2,e3,s3,e4=(power_coeff(r,j,ext) for j,ext in
                        ((2,True),(2,False),(3,True),(3,False),(4,True)))
    values=(e2,s2,e3,s3,r*r-81,e4,e2*(comb(r,2)-16))
    for a,d,c in zip(ops(A),ops(D),values):
        need(value_at_one(minus(a,d))==L*c,'operation length')
    for k in (2,3,4,5,7):
        need(value_at_one(adams(minus(A,D),k))==k**5*L,'Adams length')
    need(value_at_one(minus(product(A,flip(D)),product(D,flip(A))))==2*r*L,'endomorphism length')


def high_checks():
    for v in range(2,5):
        print('rank four Newton',v,power_coeff(4,v,True),power_coeff(4,v,False))
    for p in (0,2,3,5):
        for M in (mon_ideal(5,p,[(j,) for j in range(5)]),
                  sample(p,2,4,2,1,(0,0),19),sample(p,3,3,2,1,(0,0,0),31)):
            B=audit(M)
            A,D=polynomial(B[:3]),polynomial(B[3:])
            compare_ops(A,D,sum(M[2]))
            if ranks(total(B))[1]==5:
                C=minus(B[1],B[0])
                d=sum(x*y for x,y in C.items())
                for j in (1,2):
                    e=powers(C,5,True)
                    need(value_at_one(minus(e[5-j],flip(e[j],d)))==0,'K paired powers')
    A,D=polynomial(MIX[:3]),polynomial(MIX[3:])
    compare_ops(A,D,7652)
    need(value_at_one(minus(flip(lam(A),64),lam(A)))==12*7652,'front reflection')
    for E in (MIX,pure([0,5,11,21,27,32])):
        A=polynomial(E[:3])
        d=sum(i*x for i,x in A.items())
        e=powers(A,4,True)
        D=polynomial(E[3:])
        L=sum(h_from(E))
        need(value_at_one(minus(e[3],flip(D,d)))==11*L,'third front correction')
        need(value_at_one(minus(e[4],{d:1}))==-12*L,'fourth front correction')

def bernstein_matrix(n):
    # Invert collocation at i/n.  Columns are the Bernstein basis.
    a=[[Q(comb(n,j)*i**j*(n-i)**(n-j),n**n) for j in range(n+1)]
       +[int(i==j) for j in range(n+1)] for i in range(n+1)]
    for j in range(n+1):
        need(a[j][j]!=0,'interpolation pivot')
        a[j]=[x*Q(1,a[j][j]) for x in a[j]]
        for i in range(n+1):
            if i!=j:
                t=a[i][j]
                a[i]=[x-t*y for x,y in zip(a[i],a[j])]
    return [r[n+1:] for r in a]


def front_tests(u,c,left,neg):
    x=4*u+2
    t=c+4*u*u-2
    var=t-x*x*Q(1,9)
    w=t-2*u*x+9*u*u
    R=2*(u+1)**4-7*u**4+w*w*Q(1,9)
    Z=-2*(u+1)**3+7*u**3+(x-9*u)*w*Q(1,9)
    H=(3*c*c+(84*(5-2*u)**4 if left else 0))*Q(1,4)
    c4=u**4-u*u*c*Q(1,2)+c*c*Q(1,8)+u*Z*Q(1,3)-R*Q(1,4)+u*u*var*Q(1,9)
    q=(H+6*c+4)*Q(1,4)
    g=Q(187,16)*(5*x-t)+Q(153,32)*(45-x)-432
    return (var,g,H-R,c4,H-9*c*c*Q(1,4) if neg else H,q-Z,(H-R)*var-(Z-q)**2)


def mid_subdivide(line):
    a,b=[],[]
    while line:
        a.append(line[0])
        b.append(line[-1])
        line=[(x+y)*Q(1,2) for x,y in zip(line,line[1:])]
    return tuple(a),tuple(b[::-1])


def transpose(grid):
    return tuple(zip(*grid))


def split_grid(grid):
    pair=[mid_subdivide(r) for r in grid]
    return tuple(transpose(tuple(a[j] for a in pair)) for j in (0,1))


def tensor_bernstein(values,U,C):
    def apply(a,x):
        return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in transpose(x)) for row in a)
    return apply(U,transpose(apply(C,transpose(values))))


def cell_count(grids,depth,counts,cap):
    bad=[max(map(max,a))<0 for a in grids]
    for j in range(6):
        if (bad[j] if j<5 else bad[5] and bad[6]):
            counts[j]+=1
            return depth
    need(depth<cap,'Bernstein undecided')
    pair=[split_grid(g) for g in grids]
    return max(cell_count([s[i] for s in pair],depth+1,counts,cap) for i in (0,1))


def front_certificate():
    U=bernstein_matrix(8)
    C=bernstein_matrix(4)
    counts=Counter()
    depths=[]
    for left,lo,hi in ((True,Q(47,25),Q(5,2)),(False,Q(5,2),Q(4))):
        for neg,bot,top in ((True,-27,0),(False,0,15)):
            xs=[lo+(hi-lo)*Q(i,8) for i in range(9)]
            ys=[bot+(top-bot)*Q(i,4) for i in range(5)]
            vals=[[front_tests(x,y,left,neg) for y in ys] for x in xs]
            grids=[tensor_bernstein([[v[j] for v in row] for row in vals],U,C) for j in range(7)]
            depths.append(cell_count(grids,0,counts,30))
    print('two-generator certificate',depths,sorted(counts.items()),sum(counts.values()))
    x=Q(238,25)
    need(126*(x*Q(1,9))**4-168*(x*Q(1,9))**3+36*(x*Q(1,9))**2<0,
         'fourth class threshold')
    return depths,counts

def degree_space(p,n,R,d):
    cells=[(i,u) for i in range(n) for u in mono(5,d)]
    return cells,echelon(({(i,times(u,w)):a for a,i,u in row}
                         for row in R if d>=len(row[0][2]) for w in mono(5,d-len(row[0][2]))),p)


def binary():
    out={}
    for k in (3,4):
        R=toe(2,2,k,2,1,(0,0),11)[:-1]
        cells,base=degree_space(2,2,R,2)
        free=[x for x in cells if x not in base]
        count=Counter()
        need(len(free)==(8 if k==3 else 4),'quadratic dimension')
        for m in range(1,2**len(free)):
            r=[(1,i,u) for j,(i,u) in enumerate(free) if m&(1<<j)]
            M=quotient(5,2,2,R+[r],5)
            B=audit(M)
            need(total(B)[:2]==(2,7),'minimal extra relation')
            count[total(B)[2]]+=1
        out[k]=dict(count)
        print('binary all extra quadrics',k,sorted(count.items()))
    return out


def times_col(r,w,p):
    col={}
    for a,i,u in r:
        add(col,(i,times(u,w)),a,p)
    return col


def nullspace(cols,p):
    base={}
    for i,r in enumerate(cols):
        v=dict(r)
        co={i:1}
        while v:
            j=max(v)
            if j not in base:
                f=pow(v[j],-1,p) if p else Q(1,v[j])
                a,b={},{}
                axpy(a,f,v,p)
                axpy(b,f,co,p)
                base[j]=(a,b)
                break
            a,b=base[j]
            f=-v[j]
            axpy(v,f,a,p)
            axpy(co,f,b,p)
        else:
            yield co


def direct_t1(p,n,R,M):
    # A cycle of the exterior presentation complex projects to F1 tensor M.
    # Project all syzygies tensored with all generators as well.
    h=M[2]
    L=sum(h)
    piv=[]
    for d in range(len(h)):
        cells,base=degree_space(p,n,R,d)
        need(len(cells)-len(base)==h[d],'normal dimensions')
        piv.append(base)
    def project(u,j):
        if len(u)>=len(h):
            return {}
        return reduce_row({(j,u):1},piv[len(u)],p)
    degrees=[len(r[0][2]) for r in R]
    syz,positive=0,0
    for d in range(1,len(h)+max(degrees)):
        dom=[(i,w) for i,t in enumerate(degrees) if d>=t for w in mono(5,d-t)]
        cols=[times_col(R[i],w,p) for i,w in dom]
        proj=[{(i,b):a for b,a in project(w,j).items()} for i,w in dom for j in range(n)]
        rels=[]
        for c in nullspace(cols,p):
            for j in range(n):
                rels.append(mul({i*n+j:v for i,v in c.items()},proj,p))
        d2=rank(rels,p)
        syz+=d2
        def symcols():
            for col in cols:
                for j in range(n):
                    yield {(min(i,j),max(i,j),w):v for (i,w),v in col.items()}
        for c in nullspace(symcols(),p):
            rels.append(mul(c,proj,p))
        positive+=rank(rels,p)-d2
    s=balanced(M,False)
    t0,t1=diag(M,0,2)[:2]
    need(t1==(len(R)-n)*L+t0-syz,'Tor one presentation')
    ker=2*s-t0 if p==2 else 0
    h3=t1-positive+ker
    q=s if p==2 else t0-s
    need(ker>=0 and h3-q==(len(R)-n)*L+s-syz-positive,'sector correction')
    if p!=2:
        need((q,h3)==diag(M,-1,2)[:2],'signed projection')
    return (t0,t1,s,q,syz,positive,ker,h3)


def tor_examples():
    for p in (2,3,5,0):
        k=mon_ideal(5,p,[(i,) for i in range(5)])
        R=[[(1,0,(j,))] for j in range(5)]
        r=direct_t1(p,1,R,k)
        need(r[-1]==(6 if p==2 else 5),'residue correction')
        A=mon_ideal(5,p,[(0,0),(0,1),(1,1),(2,),(3,),(4,)])
        for M in (k,A,direct_sum(k,k),dual(A)):
            B=audit(M)
            reverse_check(M,B)
            tor_audit(M,B)
        for n in (2,3):
            seed={(2,3):11,(3,3):7}.get((p,n),41)
            R=dense(p,n,6,seed)
            if p==0 and n==3:
                continue
            M=quotient(5,p,n,R,4)
            B=audit(M)
            need(total(B)[:2]==(n,n+5),'Tor test width')
            row=direct_t1(p,n,R,M)
            print('Tor linear',p,n,M[2],row)
        R=toe(p,2,4,2,1,(0,0),19)
        M=quotient(5,p,2,R,5)
        B=audit(M)
        row=direct_t1(p,2,R,M)
        print('Tor mixed',p,2,M[2],row)
        if p!=2:
            need(row==(10,51,9,1,9,0,0,51),'mixed Tor example')
        R=toe(p,3,5,2,1,(0,0,0),19)
        M=quotient(5,p,3,R,5)
        B=audit(M)
        need(total(B)[:2]==(3,8),'three row presentation')
        if p in (3,5):
            row=direct_t1(p,3,R,M)
            need(row==(24,107,18,6,17,0,0,107),'large tensor example')
            print('Tor mixed',p,3,M[2],row)


def structured():
    isotropic(hm_rows())
    for p in (2,3,5,0):
        R=[[(1,0,(i,)),(1,1,((i+1)%5,))] for i in range(5)]
        R.extend([[(1,0,tuple(range(5)))],[(1,1,(i,i)) for i in range(5)]])
        cyc=quotient(5,p,2,R,9)
        for name,M,b in [('C5',cyc,(2,7,21,30,18,4)),('Pfaffian',pfaff(6,p),(1,7,16,16,7,1)),
                         ('inverse',compressed(5,p),(1,14,35,35,14,1)),
                         ('HM',hm(p),(5,15,29,37,20,2))]:
            B=audit(M)
            need(total(B)==b,'structured '+name)
            reverse_check(M,B)
            print(name,p,M[2],compact(B))
        if p in (5,0):
            M=tango(5,p)
            need(total(audit(M))==(3,10,26,36,22,5),'Tango module')
        for name,mod in [('S5',symmetric_example(p)),('linked',linked(p))]:
            tab=audit(mod)
            reverse_check(mod,tab)
            expected={0:34,2:21,3:37,5:25}[p] if name=='S5' else 15
            need(total(tab)[2]==expected,'symmetric or linked')
            print(name,p,mod[2],compact(tab))
        # Strong Lefschetz is not assumed in the hyperplane checks.
        V=sample(p,2,3,2,1,(0,0),19)
        mats=V[3]
        for j in range(5):
            r=sum(rank(m[j],p) for m in mats)
            dualr=sum(rank(m[j],p) for m in dual(V)[3])
            need(r==dualr<sum(V[2]),'hyperplane dimensions')

def kpr_matrix(p):
    def quad(i):
        return {(i,i):1}
    a,b,e,f=[quad(i) for i in range(4)]
    c={(0,3):1,(1,2):-1}
    d={(0,3):-1,(1,2):-1}
    def neg(v):
        return {i:-x for i,x in v.items()}
    A=[[{},neg(a),neg(b),neg(c)],[a,{},neg(d),neg(e)],
       [b,d,{},neg(f)],[c,e,f,{}]]
    B=[[{},f,neg(e),d],[neg(f),{},c,neg(b)],
       [e,neg(c),{},a],[neg(d),b,neg(a),{}]]
    def columns(X,t):
        if t<0:
            return
        for i in range(4):
            for w in mono(4,t):
                yield {(j,times(m,w)):r for j in range(4) for m,r in X[j][i].items()}
    def check_product(X,Y):
        for j in range(4):
            for k in range(4):
                r={}
                for i in range(4):
                    for u,x in X[j][i].items():
                        for v,y in Y[i][k].items():
                            add(r,times(u,v),x*y,p)
                need(not r,'KPR product')
    check_product(A,B)
    check_product(B,A)
    diff=[]
    for t in range(5):
        dim=4*comb(3+t,3)
        diff.append((dim-rank(columns(A,t),p)-rank(columns(B,t-2),p),
                     dim-rank(columns(B,t),p)-rank(columns(A,t-2),p)))
    print('KPR section defects',p,diff)
    need(any(x>0 for x,y in diff) and any(y>0 for x,y in diff),'KPR outer groups')
    return diff


def bracket(p):
    # The infinitesimal action of sl4 on wedge pairs, in a trace-zero basis.
    pairs=list(combinations(range(4),2))
    B=[{(i,j):1} for i in range(4) for j in range(4) if i!=j]
    B.extend({(i,i):1,(3,3):-1} for i in range(3))
    def row(M):
        a={}
        for I in pairs:
            for i,j in M:
                if j not in I:
                    continue
                w=tuple(i if x==j else x for x in I)
                if w[0]!=w[1]:
                    add(a,(I,tuple(sorted(w))),M[i,j]*(1 if w[0]<w[1] else -1),p)
        return a
    return rank((row(M) for M in B),p)

def centered_identity(u,rows):
    # Compare the signed pair sum with the fourth and second centered moments.
    need(sum(rows.values())==4 and sum(i*w for i,w in rows.items())==4*u,'centering')
    pair=lam(rows)
    d=sum(v*((x-2*u)**4 if x>2*u else -(x-2*u)**4) for x,v in pair.items())
    s2=sum(v*(i-u)**2 for i,v in rows.items())
    s4=sum(v*(i-u)**4 for i,v in rows.items())
    tail=sum(v*(i-2*u)**4 for i,v in pair.items() if i>2*u)
    need(d==4*s4-3*s2*s2+2*tail,'center identity')
    return d


def bound_tests():
    for a in ((1,)*9,(1,1,1,2,2,2,3,3,5),(3,)*9,(2,3,5,7,11,13,15,17,42)):
        rows=plus({-1:2,0:-7},Counter(a))
        u=Q(sum(a)-2,4)
        centered_identity(u,rows)
    for i in range(51):
        t=Q(i,10)
        need(Q(187,16)*t+Q(153,32)-t*(5-t)**2==(t-Q(3,4))**2*(Q(17,2)-t),
             'tangent majorant')
        need(32-(1+t)*(5-t)**2==(1-t)**2*(7-t),'slope maximum')
    for p in (2,3,5,0):
        need(bracket(p)==(14 if p==2 else 15),'exceptional action')
        need(kpr_matrix(p)==[(0,0),(0,0),(1,1),(0,0),(0,0)],'KPR low sections')
    depths,counts=front_certificate()
    need(depths==[13,3,3,6] and counts==Counter({0:5,1:4,2:17,3:3,4:3,5:5}),
         'certificate tree')
    need(schur((1,20,157,570,576))[-1]>0,'fourth complete class')


def reject_examples():
    names=[]
    def fails(name,msg,f,*args):
        need(name not in names,'duplicate control')
        try:
            f(*args)
        except RuntimeError as err:
            need(str(err)==msg,'control diagnostic '+name+' got '+str(err))
            names.append(name)
            return
        raise RuntimeError('accepted '+name)
    def wrong(name,test):
        fails(name,name,need,test,name)
    I=[{0:1}]
    Z=[{}]
    fails('non-complex','d squared',short_complex,I,I,1,5)
    fails('middle homology','middle exactness',short_complex,Z,Z,1,3)
    fails('bad middle rank','middle dimension',short_complex,I,Z,2,3)
    fails('nonfield','field characteristic',prime_field,9)
    fails('empty generators','no generators',quotient,5,2,0,[],3)
    fails('free polynomial quotient','no zero layer by cutoff',quotient,5,2,1,[],3)
    fails('positive dimensional support','missing pure power',mon_ideal,5,2,[(0,),(1,)])
    fails('early gap','premature cutoff',quotient,5,3,2,[[(1,0,(i,))] for i in range(5)],3,(0,2))
    fails('nonhomogeneous column','inhomogeneous relation',quotient,5,5,2,[[(1,0,(0,)),(1,1,(0,))]],3,(0,1))
    fails('constant relation','inhomogeneous relation',quotient,5,2,1,[[(1,0,())]],3)
    fails('wrong variable','bad monomial',quotient,5,5,1,[[(1,0,(5,))]],3)
    fails('unaligned actions','missing action layer',checkmod,(5,2,(1,),[]))
    V=(2,3,(1,1,1),[[I,Z],[Z,I],[Z,Z]])
    fails('noncommuting endomorphisms','noncommuting actions',checkmod,V)
    fails('BGG square','exterior differential',bgg,V)
    fails('wrong alternating ranks','Euler',ranks,(1,5,9,10,5,1))
    fails('rank zero','rank positivity',ranks,(1,1,1,1))
    fails('duplicate pure shift','strict degrees',pure,(0,1,2,2,4,5))
    fails('nonpositive cone coefficient','positive combination',linear_comb,[(0,MIX)])
    fails('fractional cone point','fractional diagram',linear_comb,[(Q(1,2),MIX)])
    fails('bad Hilbert vector','Hilbert numerator',hilb_check,MIX,(1,))
    fails('pole in section difference','pole',value_at_one,{0:1,1:-1})
    fails('nonintegral Newton','Newton denominator',exact_div,{0:1},3)
    fails('zero power','Adams exponent',adams,P,0)
    fails('graded survivor from scalar data','graded doubling obstruction',graded_ok,MIX,h_from(MIX))
    fails('incorrect front numerator','front minus back',graded_test,MIX,(2,8))
    fails('pure numerical obstruction','generated Chern sign',gen_chern,pure((0,5,11,21,27,32)))
    fails('BR wrong column count','cover data',cover,[1]*6,[0,0])
    fails('BR wrong shift regime','cover data',cover,[1]*7,[0,1])
    fails('nonpositive asymptotic coefficient','coefficient positivity',positive,[1,0,2])
    fails('threshold violates ratio','threshold ratio',threshold,2,Q(21,4))
    fails('two row moment extrapolation','moment gap',compare_moment,threshold(2,Q(2561,500))[1],moment([1,3,4,5,6]))
    fails('inconclusive Bernstein cell','Bernstein undecided',cell_count,[((0,),)]*7,0,Counter(),0)
    fails('miscentered reflection','centering',centered_identity,3,{1:4})
    for title,j,ext,w in [('lost square sign',2,True,12),('symmetric wrong sign',2,False,-12),
                          ('cube omits divided factor',3,True,185),('cube sign',3,True,-23),
                          ('symmetric cube omission',3,False,91),('fourth sign',4,True,24),
                          ('line bundle shortcut',4,True,0)]:
        fails(title,'wrong operation coefficient',expect_sign,4,j,ext,w)
    k=mon_ideal(5,2,[(i,) for i in range(5)])
    l=mon_ideal(5,5,[(i,) for i in range(5)])
    fails('binary eigensplitting','invalid eigenspace',diag,k,-1)
    fails('Tango in small characteristic','Wronskian characteristic',tango,5,3)
    fails('nonisotropic columns','monad isotropy',isotropic,[((0,1),(0,2)),((1,2),(2,3))])
    fails('zero projective witness','invalid point',rank_witness,[],2,1,(0,)*5)
    fails('full rank witness','no rank drop',rank_witness,[[(1,0,(0,))]],2,1,(1,0,0,0,0))
    wrong('trace split by four in F2',4%2!=0)
    wrong('binary symmetric diagonal injectivity',rank([{0:2}],2)==1)
    wrong('binary Lie identification',bracket(2)==15)
    wrong('exterior replaces symmetric in F2',balanced(k,False)==balanced(k,True))
    wrong('binary residue has no norm kernel',direct_t1(2,1,[[(1,0,(i,))] for i in range(5)],k)[-2]==0)
    wrong('naive Tor upper bound',diag(direct_sum(l,l),-1)[1]<=12)
    A=mon_ideal(5,5,[(0,0),(1,1),(0,1),(2,),(3,),(4,)])
    wrong('free conormal for ACI',diag(A,0,2)[1]==6*sum(A[2]))
    wrong('cyclic dual',total(table(dual(A)))[0]==1)
    V=sample(5,3,5,2,1,(0,0,0),19)
    wrong('width five tensor at most length',balanced(V,True)+balanced(V,False)<=sum(V[2]))
    wrong('numerical first shift guarantees all twists',chern({10-i:y for i,y in polynomial(MIX[:3]).items()},4)[4]>=0)
    wrong('elementary signs imply Schur signs',min(schur((1,1,2,1,1)))>=0)
    wrong('spurious cubic cancellation',value_at_one(adams(P,3))==81)
    wrong('forgot dual shift',flip(flip(P),5)==P)
    wrong('rank three signed square',-1==16-3)
    wrong('rank four cubic zero tails',-1==-power_coeff(4,3,True))
    wrong('HM outer vanishing',sum(hm(3)[2])==0)
    need(len(names)>=40,'negative count')
    for name in names:
        print('caught',name)
    print('negative controls',len(names))


def main():
    mixed()
    residue_tails()
    moment_audit()
    bound_tests()
    high_checks()
    structured()
    tor_examples()
    b=binary()
    need(b[3]=={15:8,16:4,18:2,19:8,20:4,21:3,22:10,23:16,24:40,27:160}
         and b[4]=={15:8,17:4,19:2,21:1},'binary histogram')
    s=scan()
    need(sum(v[0] for v in s.values())==171,'width count')
    reject_examples()
    print('PASS')


if __name__=='__main__':
    main()
