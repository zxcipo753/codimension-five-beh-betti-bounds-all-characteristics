"""Exact checks for the codimension-five exterior square argument. No file access."""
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


def quotient(c, p, n, rel, cap):
    """Degree zero generators. A relation is a list of (coefficient,generator,sorted monomial)."""
    prime_field(p)
    need(n > 0, 'no generators')
    by = defaultdict(list)
    for rr in rel:
        need(bool(rr), 'empty relation')
        d = len(rr[0][2])
        for _, i, u in rr:
            need(0 <= i < n, 'bad generator')
            need(len(u) == d and d > 0, 'inhomogeneous relation')
            need(tuple(sorted(u)) == u and all(0 <= x < c for x in u), 'bad monomial')
        by[d].append(rr)
    h, X, previous = [], [], []
    for d in range(cap+1):
        cells = [(i, u) for i in range(n) for u in mono(c, d)]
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


def diag(M, sector=0):
    """Homology of differences on M tensor_k M. Sector +1 or -1 includes Koszul sign."""
    c, p, h, X = M
    need(sector in (-1, 0, 1) and not (sector and p == 2), 'invalid eigenspace')
    ix = [(d, i) for d, n in enumerate(h) for i in range(n)]
    vec = []
    for x in range(c):
        vec.append({a: {(a[0]+1, j): b for j, b in X[a[0]][x][a[1]].items()} for a in ix})
    H = []
    b = []
    for i in range(c+1):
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


def rr(a, n, t):
    def binpoly(m):
        return Q(prod(m-i for i in range(n)), prod(range(1, n+1)))
    v = sum(coef*binpoly(t+n-j) for j, coef in a.items())
    need(Q(v).denominator == 1, 'RR integrality')
    return v


def bundle_audit(B, L):
    c = len(B)-1
    r = hk(B)
    P = polynomial(B)
    need(local_length(P, c) == L, 'length')
    for k in (2, 3, 5, 7):
        need(local_length(adams(P, k), c) == L*k**c, 'Adams length')
    for i in range(1, c+1):
        A = {j: (-1)**(i-1)*x for j, x in polynomial(B[:i]).items()}
        D = minus(A, {j: (-1)**(i-1)*x for j, x in P.items()})
        need(sum(A.values()) == sum(D.values()) == r[i-1], 'bundle rank')
        C = chern(A, c-1)
        need(C == chern(D, c-1), 'two ends')
        need(not any(C[r[i-1]+1:]), 'excess Chern class')
        if i == 3 and c == 5:
            need(local_length(minus(lam(A), lam(D)), 5) == (r[2]-16)*L, 'lambda length')
            for twist in (-5, 0, 4):
                need(rr(A, 4, twist) == rr(D, 4, twist), 'RR equality')


def eg(b):
    c = len(b)-1
    r = ranks(b)
    need(all(r[i-1] >= max(i, c+1-i) for i in range(2, c)), 'syzygy bound')


def walker(b):
    need(sum(b) >= 1 << (len(b)-1), 'total rank')


def br(b):
    c = len(b)-1
    p = b[0]
    if b[1] == p+c-1:
        need(b[2] == comb(p+c-1, c-2), 'Buchsbaum-Rim equality')


def middle(b):
    need(len(b) == 6 and ranks(b)[2] >= 4, 'middle rank')


def aci(b):
    if b[0] == 1 and b[1] == len(b):
        c = len(b)-1
        need(b[2] >= comb(c, 2), 'almost intersection')


def binomial(b):
    need(all(z >= comb(len(b)-1, i) for i, z in enumerate(b)), 'below binomial')


def audit(M, name='', selftor=False, expected=None):
    checkmod(M)
    B = table(M)
    b, h = total(B), M[2]
    r = hk(B)
    hilb_check(B, h)
    bundle_audit(B, sum(h))
    eg(b)
    walker(b)
    if M[0] == 5:
        gen_chern(B)
    for a in (b, b[::-1]):
        br(a)
        aci(a)
    if M[0] == 5:
        middle(b)
    if expected is not None:
        need(expected == b, 'benchmark totals')
    U = table(dual(M))
    top = M[0]+len(h)-1
    need(all({top-j: x for j, x in v.items()} == u for v, u in zip(B, U[::-1])), 'Ext reversal')
    if name:
        print(name, 'h', h, 'beta', b, 'r', r, compact(B))
    if selftor:
        T = tor_audit(M, B)
        if name:
            print('  self Tor', T)
    if any(a < comb(M[0], i) for i, a in enumerate(b)):
        print('recheck candidate', compact(B), M)
        raise RuntimeError('below binomial')
    return B


def linear_relations(c, p, n, m, seed):
    state = seed
    rel = []
    for _ in range(m):
        row = []
        for i in range(n):
            for j in range(c):
                state = (48271*state) % 2147483647
                a = (state % p) if p else state % 5-2
                if a:
                    row.append((a, i, (j,)))
        if row:
            rel.append(row)
    return rel


def ff(c, p, n, m, seed, cap=5):
    return quotient(c, p, n, linear_relations(c, p, n, m, seed), cap)


def rank_drop(n, m, seed, pt):
    need(len(pt) == 5 and any(pt) and set(pt) <= {0, 1}, 'projective point')
    cols = []
    for row in linear_relations(5, 2, n, m, seed):
        z = {}
        for a, i, u in row:
            add(z, i, a*pt[u[0]], 2)
        cols.append(z)
    need(rank(cols, 2) == n-1, 'projective rank drop')


def polynomial_grid(j):
    # Coefficients of c_j(t,y), or the Hilbert deficit for j=0, in t^a y^b.
    if not j:
        return {(0, 0): Q(29, 9), (0, 1): Q(-4, 3), (1, 2): Q(-2, 3),
                (2, 3): Q(-4, 27), (3, 4): Q(-1, 81)}
    coeff = {}
    a = {0: 1}
    for b in range(j+1):
        for i, w in a.items():
            coeff[i, b] = Q((-1)**b*comb(4+j, j-b)*w, prod(range(1, b+1)))
        a = convolution(a, {0: 1, 1: -b})
    return coeff


def bern(g):
    # Bernstein rectangle on 0<=t<=1, 0<=y<=5, bidegree (3,4).
    return tuple(tuple(sum(a*Q(comb(i, r)*comb(j, s)*5**s, comb(3, r)*comb(4, s))
                          for (r, s), a in g.items()) for j in range(5)) for i in range(4))


def splitrow(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = tuple(Q(a+b, 2) for a, b in zip(row, row[1:]))
    return tuple(left), tuple(right[::-1])


def splitgrid(g, flip):
    if flip:
        a, b = splitgrid(tuple(zip(*g)), False)
        return tuple(zip(*a)), tuple(zip(*b))
    return tuple(zip(*(splitrow(row) for row in g)))


def rectangles(grids, depth=0):
    for j, g in enumerate(grids):
        if all(x > 0 if j == 0 else x < 0 for row in g for x in row):
            return 1, depth
    need(depth < 13, 'uncertified rectangle')
    parts = zip(*(splitgrid(g, depth % 2) for g in grids))
    l, r = [rectangles(part, depth+1) for part in parts]
    return l[0]+r[0], max(l[1], r[1])


def first_three():
    G = tuple(bern(polynomial_grid(j)) for j in range(5))
    result = rectangles(G)
    need(result == (118, 13), 'subdivision count')
    print('First three pure, rational rectangles and depth', result)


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


def macaulay(a, i):
    need(i >= 1 and a >= 0, 'Macaulay input')
    z = 0
    for k in range(i, 0, -1):
        if not a:
            break
        hi, lo = k+1, k
        while comb(hi, k) <= a:
            hi *= 2
        while hi > lo+1:
            mid = (hi+lo)//2
            if comb(mid, k) <= a:
                lo = mid
            else:
                hi = mid
        a -= comb(lo, k)
        z += comb(lo+1, k+1)
    return z


def growth(h):
    need(h and h[0] == 1, 'cyclic Hilbert start')
    for i in range(1, len(h)-1):
        need(h[i+1] <= macaulay(h[i], i), 'Macaulay growth')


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


def model_examples():
    for c in range(2, 7):
        b = tuple(comb(c, i) for i in range(c+1))
        k = mon_ideal(c, 0, [(i,) for i in range(c)])
        B = audit(k, 'Koszul '+str(c), True, b)
        need(B == pure(tuple(range(c+1))), 'linear resolution')
        need(ranks(b) == tuple(comb(c-1, i) for i in range(c)), 'Pascal ranks')
        exponents = (2, 3)+(1,)*(c-2)
        N = mon_ideal(c, 101, [(i,)*e for i, e in enumerate(exponents)])
        A = audit(N, 'CI '+str(c), True, b)
        need(all(Counter(map(sum, combinations(exponents, i))) == v
                 for i, v in enumerate(A)), 'CI degrees')
    N = mon_ideal(5, 101, [(i, i) for i in range(5)])
    audit(N, 'five quadrics', False, (1, 5, 10, 10, 5, 1))
    for p in (0, 2, 101):
        N = mon_ideal(5, p, list(mono(5, 2)))
        audit(N, 'square-zero '+str(p), True, (1, 15, 40, 45, 24, 5))
        N = mon_ideal(5, p, [(0, 0), (1, 1), (0, 1), (2,), (3,), (4,)])
        audit(N, 'ACI '+str(p), True, (1, 6, 14, 16, 9, 2))
        N = compressed(5, p)
        audit(N, 'compressed '+str(p), True, (1, 14, 35, 35, 14, 1))
        N = hm(p)
        need(N[2] == (5, 10, 10, 2), 'Horrocks-Mumford Hilbert')
        audit(N, 'HM '+str(p), p == 101, (5, 15, 29, 37, 20, 2))
    for p in (0, 101):
        audit(pfaff(23, p), 'Pfaffian '+str(p), True, (1, 7, 16, 16, 7, 1))
        audit(tango(5, p), 'Tango P4 '+str(p), p == 101, (3, 10, 26, 36, 22, 5))
        audit(tango(6, p), 'Tango P5 '+str(p), False, (6, 20, 99, 222, 226, 110, 21))
    for c in (4, 5, 6):
        N = mon_ideal(c, 101, list(mono(c, 3)))
        growth(N[2])
        audit(N, 'third power '+str(c))
    h = [0, 0]
    for c in (4, 5, 6):
        for d in (2, 3):
            for t in range(1, d):
                G = [(i,)*d for i in range(c)]
                for i in range(3):
                    u = tuple(sorted((0,)*t+(1,)*(d-1)+(2,)*i))
                    K = mon_ideal(c, 101, G+[u])
                    growth(K[2])
                    audit(K, '', sum(K[2]) <= 14)
                    h[0] += 1
    for p in (0, 2, 3, 101):
        for n in range(2, 6):
            if p == 0 and n > 3:
                continue
            for seed in (n+123, 17):
                for m in (tuple(dict.fromkeys((n+5, 3*n+1))) if p else (4*n,)):
                    try:
                        M = ff(5, p, n, m, seed, n+1 if p else 3)
                    except RuntimeError as e:
                        if str(e) != 'no zero layer by cutoff':
                            raise
                        points = {(2, 4, 9, 127): (0, 0, 1, 1, 0), (2, 5, 10, 17): (0, 1, 0, 1, 1)}
                        need((p, n, m, seed) in points, 'unclassified cutoff')
                        rank_drop(n, m, seed, points[p, n, m, seed])
                        h[1] += 1
                        continue
                    show = p == 101 and seed != 17 and m == n+5
                    audit(M, 'linear q=5, p='+str(n) if show else '', sum(M[2]) <= 9)
                    h[0] += 1
    need(h == [71, 2], 'search counts')
    print('Extra finite tests', h[0], 'certified nonfinite presentations', h[1])


def cone():
    for c in (4, 5, 6):
        count, b, r = 0, 1000, 1000
        for t in combinations(range(1, 17), c):
            D = pure((0,)+t)
            R = hk(D)
            count += 1
            b = min(b, total(D)[2])
            r = min(r, R[2])
        need((count, b, r) == {4: (1820, 3, 1), 5: (4368, 3, 1), 6: (8008, 6, 2)}[c],
             'pure enumeration')
        print('pure window', c, count, 'min b2,r3', b, r)
    for d in ((0, 1, 2, 100, 101, 102), (0, 100, 101, 102, 103, 203),
              (0, 1, 100, 101, 200, 201)):
        B = pure(d)
        b = total(B)
        print('ray', d, b, hk(B), Q(b[2], b[0]), Q(b[2], sum(b)))
    for n in (2, 5, 20, 101, 1001):
        v = total(pure((0, 1, n, 2*n, 3*n, 4*n)))
        need(Q(v[2], v[0]) == Q(4, n-1), 'vanishing ratio')
    D = linear_comb([(Q(1, 7854), pure((0, 1, 8, 18, j, 22))) for j in (20, 21)])
    need(total(D) == (3, 4, 2, 7, 11, 5) and hk(D) == (3, 1, 1, 6, 5), 'cone minimum')
    for j, scale in ((20, 127680), (21, 65520)):
        d = (0, 1, 8, 18, j, 22)
        need(total(pure(d))[0]*prod(d[1:]) == 7854*scale, 'ray normalization')
    print('integral cone minimum', compact(D), hk(D))
    D = pure((0, 5, 11, 21, 27, 32))
    b = total(D)
    need(b == (2, 7, 9, 9, 7, 2) and hk(D) == (2, 5, 4, 5, 2), 'sharp numerical test')
    h = h_from(D)
    need(sum(h) == 16632 and min(h) > 0, 'fake Hilbert')
    z = tuple(a//2 for a in h)
    w = tuple(a-b0 for a, b0 in zip(h, z))
    growth(z)
    growth(w)
    eg(b)
    walker(b)
    bundle_audit(D, sum(h))
    C = chern({11-j: a for j, a in polynomial(D[:3]).items()}, 4)
    need(C == (1, 20, 205, 1050, -5040), 'negative fourth class')
    print('fake rank four', compact(D), 'length', sum(h), 'generated Chern', C)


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


def null_correlation(p):
    # Linear syzygy given by the three alternating pairs in six coordinates.
    q = {}
    for i in range(6):
        add(q, tuple(sorted((i, i ^ 1))), (-1)**i, p)
    need(not q and len({i ^ 1 for i in range(6)}) == 6, 'null correlation')
    return mon_ideal(6, p, [(i,) for i in range(6)])


def rank_equation(r, length, h1, h2, h3, q, u):
    need(h1-h2+h3 == (16-r)*length+q+u, 'exterior length equation')


def rank_checks():
    isotropic(hm_rows())
    for p in (0, 2, 101):
        audit(null_correlation(p), '', False, (1, 6, 15, 20, 15, 6, 1))
        bgg(hm(p))
        bgg(compressed(5, p))
        # k: the square of K gives the two values of Q in the proof.
        K = mon_ideal(5, p, [(i,) for i in range(5)])
        q = balanced(K, p != 2)
        need(q == int(p == 2), 'characteristic correction')
        rank_equation(6, 1, 5+q, 0, 5+q, q, q)
    for r in (1, 2, 3):
        for L in (1, 7, 123):
            for a in (0, 1, L):
                need(-int(r == 3)*L < (16-r)*L+a, 'low rank contradiction')
    # The surviving integer pair uses only q>=4, r>=4, and the q=4 formula.
    need([(q, r) for q in range(4, 10) for r in range(4, 10)
          if q+r < 10 and q != 4] == [(5, 4)], 'remaining pair')
    short_complex([{0: 1}], [{}, {0: 1}], 2, 0)
    # Independent coefficient check of all four polynomials and the Hilbert deficit.
    for p in range(1, 9):
        for a, b in ((1, 2), (2, 5), (5, 11), (3, 19)):
            t, y = Q(1, p), Q(p*a, b-a)
            v = chern({b: p, b-a: -p-5, 0: 9}, 4)
            pol = [sum(c*t**i*y**k for (i, k), c in polynomial_grid(j).items())
                   for j in range(5)]
            need(all(pol[j]*(b-a)**j == v[j] for j in range(1, 5)), 'grid Chern expansion')
            need(pol[0] == p+5-p*(1+Q(a, 3*(b-a)))**4-9*Q(2, 3)**4, 'grid deficit')
    first_three()


def negative_controls():
    D = pure((0, 1, 2, 3, 4, 5))
    E = pure((0, 1, 5, 11, 15, 16))
    F = pure((0, 5, 11, 21, 27, 32))
    G = pure((0, 1, 2, 4, 5, 6))
    H = pure((0, 1, 2, 10, 11, 12))
    K = mon_ideal(5, 0, [(i,) for i in range(5)])
    bad = (2, 0, (1, 1, 1), [[[{0: 1}], [{}]], [[{}], [{0: 1}]], [[{}], [{}]]])
    pf = (2, 0, (1,), [[[{}], [{}]]])
    pk = mon_ideal(5, 2, [(i,) for i in range(5)])
    test = [
        ('nonzero composition', 'd squared',
         lambda: short_complex([{0: 1}], [{0: 1}], 1, 0)),
        ('nonexact pair', 'middle exactness',
         lambda: short_complex([{}], [{}], 1, 101)),
        ('misaligned arrows', 'middle dimension',
         lambda: short_complex([], [], 1, 2)),
        ('infinite coordinate line', 'missing pure power',
         lambda: mon_ideal(3, 0, [(0,), (1,), (1, 2)])),
        ('unbounded quotient', 'no zero layer by cutoff',
         lambda: quotient(2, 0, 1, [[(1, 0, (0,))]], 6)),
        ('irrelevant origin', 'projective point', lambda: rank_drop(4, 9, 127, (0, 0, 0, 0, 0))),
        ('full rank test point', 'projective rank drop', lambda: rank_drop(4, 9, 127, (1, 0, 0, 0, 0))),
        ('composite modulus', 'field characteristic', lambda: prime_field(9)),
        ('zero source', 'no generators', lambda: quotient(2, 0, 0, [], 3)),
        ('empty relation', 'empty relation', lambda: quotient(2, 0, 1, [[]], 3)),
        ('nonhomogeneous', 'inhomogeneous relation',
         lambda: quotient(2, 0, 1, [[(1, 0, (1,)), (1, 0, (1, 1))]], 3)),
        ('generator outside source', 'bad generator',
         lambda: quotient(2, 0, 1, [[(1, 1, (0,))]], 3)),
        ('alien variable', 'bad monomial',
         lambda: quotient(2, 0, 1, [[(1, 0, (2,))]], 3)),
        ('zero Hilbert layer', 'graded dimensions', lambda: checkmod((2, 0, (0,), []))),
        ('truncated actions', 'missing action layer', lambda: checkmod((2, 0, (1,), []))),
        ('absent variable', 'wrong variable count', lambda: checkmod((2, 0, (1,), [[[]]]))),
        ('missing matrix column', 'matrix width',
         lambda: checkmod((2, 0, (1,), [[[], [{}]]]))),
        ('action past top', 'matrix height',
         lambda: checkmod((2, 0, (1,), [[[{0: 1}], [{}]]]))),
        ('noncommuting', 'noncommuting actions', lambda: checkmod(bad)),
        ('BGG obstruction', 'exterior differential', lambda: bgg(bad)),
        ('crossed base rings', 'incompatible sums', lambda: direct_sum(K, pf)),
        ('nonzero monad composite', 'monad isotropy',
         lambda: isotropic([((0, 1), (2, 3)), ((2, 4), (2, 3))])),
        ('Wronskian Frobenius', 'Wronskian characteristic', lambda: tango(5, 2)),
        ('sign decomposition at two', 'invalid eigenspace', lambda: diag(pk, 1)),
        ('colliding degrees', 'strict degrees', lambda: pure((0, 1, 1, 4))),
        ('negative Betti cell', 'integral cells', lambda: hk(({0: -1}, {1: -1}))),
        ('wrong Euler', 'Euler', lambda: ranks((1, 5, 10, 10, 4, 1))),
        ('zero middle map', 'rank positivity', lambda: ranks((2, 2, 3, 3))),
        ('wrong first moment', 'moment 1', lambda: hk(D[:-1]+({6: 1},))),
        ('wrong second moment', 'moment 2', lambda: hk(({0: 1}, {1: 3}, {3: 3}, {6: 1}))),
        ('bad numerator', 'Hilbert numerator', lambda: hilb_check(D, (1, 2))),
        ('wrong saturation length', 'length', lambda: bundle_audit(D, 2)),
        ('cone subtraction', 'positive combination', lambda: linear_comb([(1, D), (-1, G)])),
        ('fractional copy', 'fractional diagram', lambda: linear_comb([(Q(1, 2), D)])),
        ('fake total', 'total rank', lambda: walker(total(G))),
        ('fake syzygies', 'syzygy bound', lambda: eg(total(H))),
        ('maximal grade impostor', 'Buchsbaum-Rim equality', lambda: br(total(E))),
        ('fake rank three', 'middle rank', lambda: middle(total(E))),
        ('top Chern in rank three', 'excess Chern class',
         lambda: bundle_audit(E, sum(h_from(E)))),
        ('negative generated class', 'generated Chern sign', lambda: gen_chern(F)),
        ('false cone BEH', 'below binomial', lambda: binomial(total(F))),
        ('fake almost intersection', 'almost intersection', lambda: aci((1, 6, 9, 10, 8, 2))),
        ('Macaulay violation', 'Macaulay growth', lambda: growth((1, 3, 1, 2))),
        ('multiple initial generators', 'cyclic Hilbert start', lambda: growth((2, 1))),
        ('invalid Adams power', 'Adams exponent', lambda: adams({1: 3}, 0)),
        ('infinite numerator', 'nonfinite numerator', lambda: local_length({0: 1}, 5)),
        ('wrong HM totals', 'benchmark totals', lambda: audit(hm(101), '', False, (4, 15, 20, 10, 1))),
        ('rank four ignores Q', 'exterior length equation',
         lambda: rank_equation(4, 1, 6, 0, 6, 1, 1)),
        ('rank three wedge dual', 'exterior length equation',
         lambda: rank_equation(3, 4, 0, 4, 0, 0, 0)),
        ('wrong char two squares', 'exterior length equation',
         lambda: rank_equation(6, 1, 6, 0, 6, 0, 0)),
        ('lost inner cohomology', 'exterior length equation',
         lambda: rank_equation(6, 1, 5, 1, 5, 0, 0)),
    ]
    need(len({t[0] for t in test}) == len(test) >= 35, 'control names')
    for name, expected, f in test:
        try:
            f()
        except RuntimeError as err:
            need(err.args == (expected,), 'unexpected reason '+name+' '+str(err))
        else:
            raise RuntimeError('accepted '+name)
    print('Named negative controls', len(test))


def power(a, n):
    out = {0: 1}
    for _ in range(n):
        out = convolution(out, a)
    return out


def small_bound(p, a):
    H = (p+4)*a
    R = prod(Q(H-j, H-j-a) for j in range(3))
    cap = Q(p+5, p*R)-1
    pts = [(Q(a, i-a), Q(a, i-a)*prod(Q(H-j, H-j-i) for j in range(3)))
           for i in range(a+1, H-2)]
    candidates = [b for z, b in pts if z <= cap]
    for (x, b), (y, h) in combinations(pts, 2):
        if y < cap < x:
            candidates.append(b+(h-b)*Q(x-cap, x-y))
    need(bool(candidates), 'empty scalar polytope')
    return p*min(candidates)


def presentation_bounds():
    # The polynomial variable is p-6. All checks use exact coefficients.
    H, J, p = {0: 10, 1: 1}, {0: 9, 1: 1}, {0: 6, 1: 1}
    K = convolution(p, power(H, 3))
    V = minus(convolution({0: 11, 1: 1}, power(J, 3)), K)
    W = minus(convolution(J, V), K)
    polys = (V, W, minus(convolution({0: 3}, K), W),
             minus(power(V, 4), convolution({0: 9}, power(W, 3))))
    for A in polys:
        need(A.get(0, 0) > 0 and min(A.values()) > 0, 'presentation polynomial')
    for p0, last in ((2, 1), (3, 2), (4, 3), (5, 9)):
        b = [small_bound(p0, a) for a in range(1, last+1)]
        need(min(b) > 9 and small_bound(p0, last+1) <= 9, 'pure first two cutoff')
        print('presentation p', p0, 'gap through', last, 'bounds', ' '.join(map(str, b)))


def mixed_ray():
    E = ({0: 2}, {1: 2, 8: 5}, {9: 2, 10: 1, 12: 3, 14: 3},
         {18: 3, 20: 3, 22: 1, 23: 2}, {24: 5, 31: 2}, {32: 2})
    h = h_from(E)
    need(sum(h) == 7652 and min(h) > 0 and hk(E) == (2, 5, 4, 5, 2), 'mixed hypothesis')
    for i in range(2):
        growth(tuple((a+i)//2 for a in h))
    R = [dict(v) for v in E]
    parts = []
    while all(R):
        d = tuple(min(v) for v in R)
        D = pure(d)
        w = min(Q(v[j], z[j]) for v, z, j in zip(R, D, d))
        parts.append((w, D))
        for v, z, j in zip(R, D, d):
            add(v, j, -w*z[j])
    need(not any(R) and len(parts) == 9 and linear_comb(parts) == E, 'mixed decomposition')
    need(gen_chern(E) == (1, 28, 326, 1820, 417), 'mixed signs')
    eg(total(E))
    walker(total(E))
    bundle_audit(E, sum(h))
    print('mixed numerical table only', compact(E), 'length', sum(h), 'pure rays', len(parts))
    # Conormal length need not be six times quotient length.
    A = mon_ideal(5, 101, [(0, 0), (1, 1), (0, 1), (2,), (3,), (4,)])
    need(diag(A) == (3, 16, 34, 36, 19, 4), 'conormal example')
    # The length of T_1^- can exceed six times the module length for a direct sum.
    k = mon_ideal(5, 101, [(i,) for i in range(5)])
    N = direct_sum(k, k)
    need(diag(N, -1)[1] == 15 and total(table(N)) == (2, 10, 20, 20, 10, 2),
         'sign sector on direct sum')


def main():
    cone()
    rank_checks()
    presentation_bounds()
    mixed_ray()
    negative_controls()
    model_examples()
    print('PASS')


if __name__ == '__main__':
    main()
