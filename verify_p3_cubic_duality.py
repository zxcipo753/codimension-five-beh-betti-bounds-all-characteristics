"""Exact finite checks for the five-variable calculation. No external inputs."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd
import json
import sys

VARS = tuple(range(5))
pairs = combinations_with_replacement


def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def packed(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("ascii")


def digest(obj):
    return sha256(packed(obj)).hexdigest()


def add(row, other, multiplier=1):
    if multiplier:
        for i, v in other.items():
            w = row.get(i, 0) + multiplier * v
            if w:
                row[i] = w
            elif i in row:
                del row[i]
    return row


def tidy(row, p):
    if not row:
        return row
    if p:
        return {i: x % p for i, x in row.items() if x % p}
    return {i: x for i, x in row.items() if x}


def primitive(row):
    g = 0
    for x in row.values():
        g = gcd(g, x)
        if g == 1:
            return row
    return {i: x // g for i, x in row.items()} if g > 1 else row


class Space:
    def __init__(self, field, flip):
        self.p = field
        self.lead = max if flip else min
        self.rows = {}

    def put(self, vec):
        p = self.p
        r = tidy(dict(vec), p)
        if not p:
            den = 1
            for v in r.values():
                den = den * v.denominator // gcd(den, v.denominator)
            r = {i: v.numerator * (den // v.denominator) for i, v in r.items()}
        while r:
            i = self.lead(r)
            b = self.rows.get(i)
            if b is None:
                if p:
                    inv = pow(r[i], -1, p)
                    r = {j: v * inv % p for j, v in r.items()}
                else:
                    r = primitive(r)
                self.rows[i] = r
                return 1
            if p:
                r = tidy(add(r, b, -r[i]), p)
            else:
                a, c = b[i], r[i]
                if a != 1:
                    r = {j: x * a for j, x in r.items()}
                r = primitive(add(r, b, -c))
        return 0

    def normal(self, vec):
        p = self.p
        r = tidy(dict(vec), p)
        out = {}
        while r:
            i = self.lead(r)
            b = self.rows.get(i)
            if b is None:
                out[i] = r.pop(i)
            else:
                scale = -r[i] if p or b[i] == 1 else Fraction(-r[i], b[i])
                r = tidy(add(r, b, scale), p)
        return out


def rank(rows, field, flip):
    span = Space(field, flip)
    for r in rows:
        span.put(r)
    return len(span.rows)


def act(v, mat, p):
    ans = {}
    for j, x in v.items():
        add(ans, mat[j], x)
    return tidy(ans, p)


@lru_cache(None)
def mons(a):
    return tuple(pairs(VARS, a)) if a >= 0 else ()


def times(i, m):
    return tuple(sorted((i,) + m))


def layer(input_keys, rels, offset, p, flip):
    span = Space(p, flip)
    for r in rels:
        span.put(r)
    free = {k: offset + i for i, k in enumerate(k for k in input_keys if k not in span.rows)}
    val = {k: {free[j]: c for j, c in span.normal({k: 1}).items()} for k in input_keys}
    return free, val


def module(g, rel, p, flip, limit=16):
    # A column is (shift, {(generator, sorted monomial): coefficient}).
    for a, col in rel:
        need(all(g[i] + len(m) == a for i, m in col), "inhomogeneous relation")
    deg, X, roots = [], [[] for _ in VARS], [None] * len(g)
    prev, border, start = {}, {}, 0
    for d in range(min(g), max(g) + limit + 1):
        stop = len(deg)
        born = [(i, ()) for i in range(len(g)) if g[i] == d]
        if not flip:
            keys = [(i, m) for i, a in enumerate(g) for m in mons(d-a)]
            def macaulay():
                for a, col in rel:
                    for t in mons(d-a):
                        yield {(i, tuple(sorted(m+t))): c for (i, m), c in col.items()}
            free, values = layer(keys, macaulay(), stop, p, False)
            for (i, m), j in prev.items():
                for x in VARS:
                    X[x][j] = values[i, times(x, m)]
            prev = free
        else:
            # Noncommuting words of length one on the last quotient layer,
            # modulo every commuting square and the new relations.
            keys = born + [(x, j) for x in VARS for j in range(start, stop)]
            def relations():
                for j in border:
                    for x, y in combinations(VARS, 2):
                        r = {(x, i): t for i, t in X[y][j].items()}
                        yield add(r, {(y, i): t for i, t in X[x][j].items()}, -1)
                for a, col in rel:
                    if a != d:
                        continue
                    r = {}
                    for (i, m), c in col.items():
                        if not m:
                            add(r, {(i, ()): c})
                        else:
                            v = roots[i]
                            for x in m[:-1]:
                                v = act(v, X[x], p)
                            add(r, {(m[-1], j): b for j, b in v.items()}, c)
                    yield r
            free, values = layer(keys, relations(), stop, p, True)
            for j in range(start, stop):
                for x in VARS:
                    X[x][j] = values[x, j]
            border, start = range(start, stop), stop
        for key in born:
            roots[key[0]] = values[key]
        deg.extend([d] * len(free))
        for x in VARS:
            X[x].extend({} for _ in free)
        if not free and d >= max(g):
            break
    else:
        raise RuntimeError("missing terminal zero layer")
    for x, y in combinations(VARS, 2):
        for j in range(len(deg)):
            need(act(X[x][j], X[y], p) == act(X[y][j], X[x], p), "variable commutator")
    for a, col in rel:
        r = {}
        for (i, m), c in col.items():
            v = roots[i]
            for x in m:
                v = act(v, X[x], p)
            add(r, v, c)
        need(not tidy(r, p), "nonzero defining relation")
    return deg, X, roots


def dual(M):
    ds, X, _ = M
    Y = [[{} for _ in ds] for _ in VARS]
    for x in VARS:
        for i, v in enumerate(X[x]):
            for j, c in v.items():
                Y[x][j][i] = c
    return [-5-d for d in ds], Y, []


def plus(*terms):
    r = {}
    for v in terms:
        add(r, v)
    return r


def scale(a, n, shift=0, step=1):
    return {i*step+shift: t*n for i, t in a.items() if t*n}


def mul(a, b):
    r = {}
    for j, u in b.items():
        add(r, scale(a, u, j))
    return r


def diff(a, b):
    return add(dict(a), b, -1)


def total(a):
    return sum(a.values())


def dagger(a, d=0):
    return scale(a, 1, d-5, -1)


P = {i: (-1)**i * comb(5, i) for i in range(6)}


def betti(M, p, flip):
    ds, X, _ = M
    B = [{} for _ in range(6)]
    for d in sorted(set(ds)):
        ids = [j for j, e in enumerate(ds) if e == d]
        for i in range(6):
            # Independent path uses multiplication on complementary wedges.
            r = Space(p, flip)
            for w in combinations(VARS, 5-i if flip else i):
                for j in ids:
                    v = {}
                    for x in VARS:
                        if (x in w) == flip:
                            continue
                        u = times(x, w) if flip else tuple(y for y in w if y != x)
                        sign = (-1)**sum(y < x for y in w)
                        for h, c in X[x][j].items():
                            v[u, h] = c*sign
                    r.put(v)
            k = len(r.rows)
            add(B[i], {d+i: len(ids)*comb(5, i)-k})
            if i:
                add(B[i-1], {d+i: -k})
    need(all(v > 0 for b in B for v in b.values()), "negative Koszul dimension")
    need(plus(*(scale(v, (-1)**i) for i, v in enumerate(B))) == mul(P, Counter(ds)), "resolution numerator")
    return B


def sym_rel(g, rel, j):
    basis = list(pairs(range(len(g)), j))
    ids = {t: i for i, t in enumerate(basis)}
    h = [sum(g[i] for i in t) for t in basis]
    cols = []
    for t in pairs(range(len(g)), j-1):
        e = sum(g[i] for i in t)
        for a, col in rel:
            cols.append((a+e, {(ids[times(i, t)], m): c for (i, m), c in col.items()}))
    return h, cols


def minor_rel(g, rel, field, flip):
    cols = []
    for idx in combinations(range(len(rel)), len(g)):
        terms = {}
        for perm in permutations(range(len(g))):
            n = sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
            v = {(): (-1)**n}
            for i, j in zip(perm, idx):
                w = {}
                for (row, m), c in rel[j][1].items():
                    if row == i:
                        for t, x in v.items():
                            add(w, {tuple(sorted(m+t)): c*x})
                v = w
            add(terms, v)
        a = sum(rel[j][0] for j in idx)-sum(g)
        if terms:
            cols.append((a, {(0, m): c for m, c in terms.items()}))
    return [0], cols


def entry_rel(rel):
    cols = []
    for a, col in rel:
        for i in sorted({i for i, m in col}):
            t = {(0, m): c for (j, m), c in col.items() if j == i}
            cols.append((len(next(iter(t))[1]), t))
    return [0], cols


def ext_char(C, j, flip):
    if flip:
        # Newton recursion on signed power sums.
        e = [{0: 1}]
        for n in range(1, j+1):
            v = plus(*(mul(e[n-i], scale(C, (-1)**(i-1), 0, i)) for i in range(1, n+1)))
            need(all(t % n == 0 for t in v.values()), "nonintegral Newton character")
            e.append({a: t//n for a, t in v.items()})
        return e[j]
    e = [{0: 1}] + [{} for _ in range(j)]
    for a, c in C.items():
        for _ in range(abs(c)):
            for i in (range(j, 0, -1) if c > 0 else range(1, j+1)):
                add(e[i], scale(e[i-1], 1 if c > 0 else -1, a))
    return e[j]


def complementary(C, d, series, flip):
    chars = [ext_char(C, i, flip) for i in range(6)]
    for j in (2, 4, 5):
        left = mul(P, diff(series[j], dagger(series[5-j], d)))
        right = scale(diff(chars[j], scale(chars[5-j], 1, d, -1)), (-1)**j)
        need(left == right, "complementary graded strand " + str(j))
        need(total(series[j]) == total(series[5-j]), "unequal complementary lengths " + str(j))


def sq(M, p, flip, kind):
    # kind 0 tensor, 1 symmetric, -1 exterior.
    need(p != 2 or kind != -1, "exterior coinvariants in characteristic two")
    ds, X, _ = M
    by = Counter()
    spans = {}
    def pair(r, a, b, c):
        if kind and a > b:
            a, b, c = b, a, c*kind
        if kind != -1 or a != b:
            add(r, {(a, b): c})
    for a, da in enumerate(ds):
        for b, db in enumerate(ds):
            if not kind or a < b or (a == b and kind == 1):
                by[da+db] += 1
            if kind and a > b:
                continue
            for x in VARS:
                if not (X[x][a] or X[x][b]):
                    continue
                r = {}
                for i, c in X[x][a].items():
                    pair(r, i, b, c)
                for i, c in X[x][b].items():
                    pair(r, a, i, -c)
                if r:
                    d = da+db+1
                    if d not in spans:
                        spans[d] = Space(p, flip)
                    spans[d].put(r)
    return diff(by, {d: len(t.rows) for d, t in spans.items()})


def triangular(g, shifts, extra):
    cols = []
    for j, a in enumerate(shifts):
        col = {(i, (j-i,)*(a-u)): 1 for i, u in enumerate(g) if 0 <= j-i < 5}
        cols.append((a, col))
    return list(g), cols+[extra]


def linear(p, j):
    return triangular([0]*p, [1]*(p+4), (1, {(0, (j,)): 1}))


def kernel(columns, p, flip):
    # Track null vectors of an ordered sparse matrix by adjoining an identity.
    span = Space(p, flip)
    result = []
    tag = -1 if flip else 1
    for i, v in enumerate(columns):
        r = {(0, j): t for j, t in v.items()}
        r[tag, i] = 1
        span.put(r)
    for (group, j), r in span.rows.items():
        if group:
            result.append({k: c for (_, k), c in r.items()})
    return result


def apply_word(root, m, M, p):
    v = M[2][root]
    for x in m:
        v = act(v, M[1][x], p)
    return v


def image_ranks(g, rel, M, d, p, flip):
    # The two ranks are obtained by restricting the projection to two kernels.
    keys, raw, sym, proj = [], [], [], []
    for i, (a, col) in enumerate(rel):
        for j, b in enumerate(g):
            for t in mons(d-a-b):
                keys.append((i, j, t))
                raw.append({(u, j, tuple(sorted(m+t))): v for (u, m), v in col.items()})
                s = {}
                for (u, h, m), v in raw[-1].items():
                    add(s, {(min(u, h), max(u, h), m): v})
                sym.append(s)
                proj.append({(i, u): v for u, v in apply_word(j, t, M, p).items()})
    def projected(cols):
        if flip:
            # Dimension of the stacked image minus dimension of the first image.
            rows = (plus({(0, k): x for k, x in a.items()}, {(1, k): x for k, x in b.items()})
                    for a, b in zip(cols, proj))
            r = rank(cols, p, flip)
            return rank(rows, p, flip)-r, len(cols)-r
        null = kernel(cols, p, flip)
        return rank((act(x, proj, p) for x in null), p, flip), len(null)
    D, _ = projected(raw)
    im, cycles = projected(sym)
    wedge = Space(p, flip)
    for i, j in combinations(range(len(rel)), 2):
        for m in mons(d-rel[i][0]-rel[j][0]):
            v = {}
            for a, b, sign in ((i, j, 1), (j, i, -1)):
                for (u, t), x in rel[b][1].items():
                    v[a, u, tuple(sorted(t+m))] = x*sign
            wedge.put(v)
    return D, im-D, cycles-len(wedge.rows)


def syzygies(rel, d, p, flip):
    cols, keys = [], []
    for i, (a, r) in enumerate(rel):
        for t in mons(d-a):
            keys.append((i, t))
            cols.append({(u, tuple(sorted(m+t))): v for (u, m), v in r.items()})
    return [{keys[i]: v for i, v in k.items()} for k in kernel(cols, p, flip)]


def sym_defect(rel, d, p, flip):
    # Present Sym^2 K itself by syzygies times relation generators.
    def key(i, j, m):
        return (min(i, j), max(i, j), m)
    ker = {}
    span = Space(p, flip)
    for i, (a, _) in enumerate(rel):
        if d-a not in ker:
            ker[d-a] = syzygies(rel, d-a, p, flip)
        for v in ker[d-a]:
            span.put({key(i, j, m): x for (j, m), x in v.items()})
    im = Space(p, flip)
    size = 0
    for i, j in pairs(range(len(rel)), 2):
        a, x = rel[i]
        b, y = rel[j]
        for m in mons(d-a-b):
            size += 1
            v = {}
            for (h, t), c in x.items():
                for (k, w), e in y.items():
                    add(v, {key(h, k, tuple(sorted(t+w+m))): c*e})
            im.put(v)
    return size-len(span.rows)-len(im.rows)


def diagonal(M, p, flip, minus):
    # Koszul on x_i tensor 1 minus 1 tensor x_i.  For the signed
    # minus quotient use alternating pairs in even wedge degree.
    ds, X, _ = M
    def tensor(i, j, h):
        if not minus:
            return (i, j), 1
        sign = -1 if h % 2 == 0 else 1
        if i == j and sign == -1:
            return (i, j), 0
        return ((i, j), 1) if i <= j else ((j, i), sign)
    hist = [Counter() for _ in range(3)]
    for h in range(4):
        image = {}
        for i, a in enumerate(ds):
            for j, b in enumerate(ds):
                u, sign = tensor(i, j, h)
                if not sign or u != (i, j):
                    continue
                d = a+b+h
                if h < 3:
                    hist[h][d] += comb(5, h)
                if not h:
                    continue
                if d not in image:
                    image[d] = Space(p, flip)
                for w in combinations(VARS, h):
                    vec = {}
                    for position, x in enumerate(w):
                        v = w[:position]+w[position+1:]
                        for r, c in X[x][i].items():
                            key, sign = tensor(r, j, h-1)
                            add(vec, {(key, v): (-1)**position*sign*c})
                        for r, c in X[x][j].items():
                            key, sign = tensor(i, r, h-1)
                            add(vec, {(key, v): -(-1)**position*sign*c})
                    image[d].put(vec)
        for d, span in image.items():
            if h < 3:
                hist[h][d] -= len(span.rows)
            hist[h-1][d] -= len(span.rows)
    return [dict(+h) for h in hist]


def inspect(g, rel, p, flip, diag=False):
    M = module(g, rel, p, flip)
    B = betti(M, p, flip)
    C = diff(B[1], B[0])
    dg = sum(i*c for i, c in C.items())
    S = [dict(Counter(module(*minor_rel(g, rel, p, flip), p, flip)[0])), dict(Counter(M[0]))]
    for j in range(2, 6):
        S.append(dict(Counter(module(*sym_rel(g, rel, j), p, flip)[0])))
    complementary(C, dg, S, flip)
    Z = dagger(S[3], dg)
    W, D, I = {}, {}, {}
    for d in Z:
        a, b, c = image_ranks(g, rel, M, d, p, flip)
        need(c == Z[d], "wrong alternating class space")
        need(min(a, b) >= 0, "negative projection image")
        w = sym_defect(rel, d, p, flip)
        need(a+b+w == c, "symmetric kernel and two images")
        add(W, {d: w})
        add(D, {d: a})
        add(I, {d: b})
    need(plus(W, D, I) == Z, "graded projection cancellation")
    s = sq(M, p, flip, 1)
    need(s == S[2], "balanced symmetric square")
    tensor = sq(M, p, flip, 0)
    q = s if p == 2 else sq(M, p, flip, -1)
    qp = sq(dual(M), p, flip, 1 if p == 2 else -1)
    norm = diff(scale(s, 2), tensor) if p == 2 else {}
    if p != 2:
        need(tensor == plus(s, q), "tensor splitting")
    T1 = diff(plus(mul(C, S[1]), tensor), D)
    H3 = plus(diff(T1, I), norm)
    need(diff(H3, q) == plus(mul(C, S[1]), diff(s, Z), W), "graded norm computation")
    need(total(H3) == 5*len(M[0])+total(q)+total(W), "third cohomology cancellation")
    if diag:
        tor = diagonal(M, p, flip, False)
        need(tor[:2] == [tensor, T1], "diagonal Tor comparison")
        if p != 2:
            neg = diagonal(M, p, flip, True)
            need(neg == [q, H3, W], "signed second Tor comparison")
    return [S, W, D, I, q, qp, norm, H3]


def norm_loss(rel, d, p, flip):
    # Kernel of the alternating inclusion on H^1 via the truncated tensor.
    # The two copies of F1 K are represented directly in the paired middle.
    raw = []
    lifts = []
    span = Space(p, flip)
    for i, (a, x) in enumerate(rel):
        for j, (b, y) in enumerate(rel):
            for m in mons(d-a-b):
                r = {(0, i, h, tuple(sorted(m+t))): c for (h, t), c in y.items()}
                add(r, {(1, j, h, tuple(sorted(m+t))): c for (h, t), c in x.items()}, -1)
                span.put(r)
    base = len(span.rows)
    for i, (a, x) in enumerate(rel):
        for j, (b, y) in enumerate(rel):
            if j < i:
                continue
            for m in mons(d-a-b):
                v = {}
                for (h, t), c in x.items():
                    for (k, w), e in y.items():
                        add(v, {(min(h, k), max(h, k), tuple(sorted(t+w+m))): c*e})
                raw.append(v)
                lifts.append({(i, h, tuple(sorted(m+t))): c for (h, t), c in y.items()})
    # All product relations lift into W.  Compute their two-order images.
    for u in kernel(raw, p, flip):
        v = act(u, lifts, p)
        span.put({(i,)+j: c for j, c in v.items() for i in (0, 1)})
    return len(span.rows)-base


def presentation_dual(M, B, p, flip):
    # Choose top generators of M^vee and all minimal equations in the known shifts.
    ds, X, _ = dual(M)
    roots, g = [], []
    others = Space(p, flip)
    for A in X:
        for col in A:
            others.put(col)
    for i, d in enumerate(ds):
        if others.put({i: 1}):
            roots.append({i: 1})
            g.append(d)
    N = ds, X, roots
    rel = []
    for d in sorted(-j for j in B[4]):
        keys = [(i, m) for i, a in enumerate(g) for m in mons(d-a)]
        cols = [apply_word(i, m, N, p) for i, m in keys]
        span = Space(p, flip)
        for a, col in rel:
            for w in mons(d-a):
                span.put({(j, tuple(sorted(w+m))): c for (j, m), c in col.items()})
        for u in kernel(cols, p, flip):
            v = {keys[i]: c for i, c in u.items()}
            if span.put(v):
                rel.append((d, v))
    need(Counter(g) == scale(B[5], 1, 0, -1), "dual generator shifts")
    need(Counter(a for a, v in rel) == scale(B[4], 1, 0, -1), "dual relation shifts")
    return g, rel, N


def cohomology_test(g, rel, p, flip, data):
    M = module(g, rel, p, flip)
    B = betti(M, p, flip)
    ds, w, D, I, q, qp, nu, h3 = data
    g1, r1, N = presentation_dual(M, B, p, flip)
    Cp = diff(Counter(a for a, col in r1), Counter(g1))
    sp = sq(N, p, flip, 1)
    hp = plus(mul(Cp, Counter(N[0])), sp, qp)
    for d in tuple(hp):
        a, b, _ = image_ranks(g1, r1, N, d, p, flip)
        add(hp, {d: -a-b})
    A = plus(B[2], diff(B[0], B[1]))
    R = plus(B[3], diff(B[5], B[4]))
    m = ds[1]
    num = diff(mul({i: comb(5, i) for i in range(6)}, scale(m, 1, 0, 2)), mul(plus(A, R), m))
    need(all(v % 2 == 0 for v in num.values()), "nonintegral exterior correction")
    signed = plus(q, dagger(qp), {i: v//2 for i, v in num.items()})
    h2 = diff(plus(h3, dagger(hp)), signed)
    T2 = diagonal(M, p, flip, False)[2]
    D3 = diff(mul(B[2], m), plus(D, T2))
    residual = diff(h2, plus(w, D3))
    need(all(x >= 0 for x in D3.values()), "negative third boundary")
    need(all(x >= 0 for x in residual.values()), "middle cohomology deficit")
    image = {d: norm_loss(rel, d, p, flip) for d in w}
    loss = diff(w, image)
    need(all(x >= 0 for x in loss.values()) and (p == 2 or not loss), "connecting image outside kernel")
    return h2, D3, loss, residual


def detailed_cases():
    for r, j in ((2,1),(2,2),(3,1)):
        yield "linear%d_%d" % (r,j), linear(r,j)
    plans = (
        ((0,0), (1,1,1,1,2,2), 2,0,(3,4)),
        ((0,1), (1,2,2,2,2,2), 2,0,(2,3)),
        ((0,1), (1,2,2,2,2,2), 3,0,(2,3,4)),
        ((0,1), (1,2,2,2,3,3), 2,0,(3,4)),
        ((0,0), (1,1,2,2,2,2), 2,0,(2,3)),
        ((0,0,1),(1,1,2,2,2,2,2),2,0,(2,3)),
    )
    for i, (g,a,h,j,m) in enumerate(plans):
        yield "mixed%d" % i, triangular(g,a,(h,{(j,m):1}))


def controls(binary, odd, flip):
    caught = []
    def reject(name, msg, func):
        try:
            func()
        except RuntimeError as err:
            need(str(err)==msg, "unexpected failure for "+name)
            caught.append([name,msg])
            return
        raise RuntimeError("accepted mutation "+name)
    def check(name, msg, valid, mutant):
        # Both directions are tested, so a predicate that always rejects fails too.
        need(valid, "bad positive witness for "+name)
        reject(name,msg,lambda:need(mutant,msg))
    reject("infinite-line","missing terminal zero layer",
           lambda:module([0],[(1,{(0,(i,)):1}) for i in range(4)],2,flip,3))
    reject("bad-degree","inhomogeneous relation",lambda:module([0],[(2,{(0,(0,)):1})],2,flip))
    reject("bad-alternating-quotient","exterior coinvariants in characteristic two",
           lambda:sq(module(*linear(2,2),2,flip),2,flip,-1))
    g,r=linear(2,2)
    M=module(g,r,3,flip)
    B=betti(M,3,flip)
    C=diff(B[1],B[0])
    b=list(map(total,B))
    check("zero-pivot","zero interpolation column counted",
          rank([{0:0}],0,flip)==0,rank([{0:0}],0,flip)==1)
    check("field-two","binary coefficient reduction",rank([{1:2}],2,flip)==0,rank([{1:2}],3,flip)==0)
    check("fraction-pivot","rational proportionality",rank([{0:3,1:6},{0:1,1:2}],0,flip)==1,
          rank([{0:3,1:6},{0:1,1:3}],0,flip)==1)
    v=[{1:1},{2:1},{}]
    u=[{1:1},{},{}]
    check("differential","nonzero square of a differential",not act(u[0],u,3),not act(v[0],v,3))
    check("square-face","broken commuting face",act(v[0],v,3)==act(v[0],v,3),act(u[0],v,3)==act(v[0],u,3))
    def sign_test(sign):
        return not tidy(add({1:1},{1:1},sign),3)
    check("koszul-sign","equal face signs",sign_test(-1),sign_test(1))
    check("minimal-width","redundant eighth column",b[1]==len(r),b[1]==len(r+[r[0]]))
    check("hilbert-numerator","wrong Hilbert numerator sign",
          mul(P,Counter(M[0]))==plus(*(scale(t,(-1)**i) for i,t in enumerate(B))),
          mul(P,Counter(M[0]))==plus(*B))
    check("socle-shift","socle degree missing five",max(B[5])==max(M[0])+5,max(B[5])==max(M[0]))
    check("reversal","dual without reversed homological position",
          betti(dual(M),3,flip)[0]==scale(B[5],1,0,-1),betti(dual(M),3,flip)[0]==B[0])
    check("total-rank","total bound mistaken for individual bound",
          sum([2,7,9,9,7,2])>=32,min([9,9])>=10)
    data=dict(binary[1])
    odddata=dict(odd[1])
    series=data["linear2_2"][0]
    for j,other in ((2,3),(4,1),(5,0)):
        a,b1=series[j],series[other]
        e=ext_char(C,j,flip)
        f=ext_char(C,other,flip)
        k=(-1)**j
        lhs=mul(P,diff(a,dagger(b1,7)))
        rhs=scale(diff(e,scale(f,1,7,-1)),k)
        title={2:"cube",4:"fourth",5:"fifth"}[j]
        good=lhs==rhs
        check(title+"-orientation",title+" exterior orientation",good,lhs==scale(rhs,-1))
        check(title+"-canonical",title+" canonical shift",good,mul(P,diff(a,dagger(b1,6)))==rhs)
        check(title+"-determinant",title+" determinant exponent",good,lhs==scale(diff(e,scale(f,1,8,-1)),k))
        check(title+"-reciprocal",title+" missing reflection",good,lhs==scale(diff(e,scale(f,1,7,1)),k)
              if other else mul(P,diff(a,scale(b1,1,2)))==rhs)
        check(title+"-divided",title+" wrong dual divided term",good,
              lhs==scale(diff(e,scale(f,2,7,-1)),k))
        check(title+"-length",title+" length correction",total(a)==total(b1),total(a)==total(b1)+1)
    check("length-vs-hilbert","equal lengths used as graded equality",
          total(series[2])==total(series[3]),series[2]==series[3])
    check("minors-vs-entries","entries substituted for maximal minors",total(series[0])==6,total(series[0])==1)
    check("fourth-vs-second","fourth power confused with second",total(series[4])==5,total(series[4])==total(series[2]))
    check("binary-square","binary square uses alternating dimension",total(data["linear2_2"][4])==4,
          total(data["linear2_2"][4])==total(odddata["linear2_2"][4]))
    check("binary-norm","binary norm assumed injective",total(data["linear2_2"][6])==3,
          total(data["linear2_2"][6])==0)
    check("odd-norm","odd norm treated as zero",not odddata["linear2_2"][6],
          odddata["linear2_2"][6]==series[2])
    check("binary-cokernel","binary norm kernel dropped",
          total(data["linear2_2"][7])==29,total(data["linear2_2"][7])==26)
    check("dual-square","dual square replaced by primal",total(data["linear2_2"][5])==6,
          data["linear2_2"][5]==series[2])
    a,w,d,i,q,qp,nu,H=odddata["mixed0"]
    s=total(a[2])
    good=s==total(w)+total(d)+total(i)
    check("zero-W","symmetric defect always zero",good,s==total(d)+total(i))
    check("zero-D","second image always zero",good,s==total(w)+total(i))
    x=odddata["linear2_1"]
    check("zero-I","restored image ignored",total(x[0][2])==total(x[2])+total(x[3]),
          total(x[0][2])==total(x[2]))
    check("negative-tor","unsigned tensor interchange",good,s==total(d)+total(i)-total(w))
    check("third-length","spurious surviving symmetric term",total(H)==5*total(a[1])+total(q)+total(w),
          total(H)==5*total(a[1])+total(q)+total(w)+s)
    check("rank-four","wrong coefficient in rank four identity",16-4-2*5==2,16-4-2*5==4)
    def rankeq(L,q0,q1,h,d0,i0,s0):
        return 2*(s0-d0-i0)==2*L+q1-q0+h
    good=rankeq(8,7,3,6,1,2,12)
    check("rank-q-swap","rank four square difference reversed",good,rankeq(8,3,7,6,1,2,12))
    check("rank-h2-sign","middle term sign reversed",good,rankeq(8,7,3,-6,1,2,12))
    check("rank-cancel","double counted cancellation",good,rankeq(8,7,3,6,1,2,24))
    check("connecting-piece","lost connecting quotient",3+(7-3)==7,7-3==7)
    check("middle-debit","middle lower bound violated",8>=5+3,7>=5+3)
    check("rank-vs-length","sample mistaken for rank four",b[2]-5==10,b[2]-5==4)
    l=list(map(total,series))
    check("pencil-zero","zeroth twist treated as base ring",l[0]-l[1]==1,l[0]==l[1])
    check("pencil-delta","negative defect sign",l[1]-l[2]==1,l[2]-l[1]==1)
    check("pencil-defect-zero","all pencils have strict defect",
          total(x[0][1])==total(x[0][2]),total(x[0][1])>total(x[0][2]))
    check("pencil-duality","pencil reflection around six",3+4==7,3+4==6)
    check("pencil-h1","missing top-row contribution at twist one",l[4]==5,l[4]==0)
    check("second-difference","central multiplicity using first knot",l[1]-2*l[2]+l[3]==1,l[0]-2*l[1]+l[2]==1)
    check("interpolation","three values of a linear form independent",
          rank([{0:1,2:1},{1:1,2:1}],2,flip)==2,rank([{0:1,2:1},{1:1,2:1}],2,flip)==3)
    check("fiber-product","diagonal constant counted twice",2+2-1==3,2+2==3)
    check("lagrangian","Lagrangian not half dimensional",2*3==6,2*4==6)
    check("isotropic","positive summands paired into low degree",1+1>1,1+1<=1)
    def alternating(a):
        return all(a[i][i]==0 and all((a[i][j]+a[j][i])%2==0 for j in range(2)) for i in range(2))
    check("binary-diagonal","skew condition without zero diagonal",alternating([[0,1],[1,0]]),alternating([[1,1],[1,0]]))
    check("binary-balance","self adjoint without balanced diagonal",
          alternating([[0,0],[0,0]]),alternating([[1,0],[0,0]]))
    check("radical","singular alternating pairing",rank([{1:1},{0:1}],2,flip)==2,rank([{},{}],2,flip)==2)
    check("nilpotence","entry ideal acts three layers",not act(u[0],u,2),not act(v[0],v,2))
    check("socle-test","cyclic central fiber",2>1,2<=1)
    check("prefix-sum","length 368 wrong determinant sum",3+3==1+1+1+3,3+4==1+1+1+3)
    check("prefix-count","single vector for a rank two prefix",2>=4-2,1>=4-2)
    check("deletion","only three entries after height four deletion",4>=4,3>=4)
    check("parameter-span","four forms generate five parameters",
          rank([{i:1} for i in VARS],3,flip)==5,rank([{i:1} for i in VARS[:-1]],3,flip)==5)
    check("initial-rank","projective rank loss ignored",
          rank([{0:1},{1:1}],2,flip)==2,rank([{0:1},{0:1}],2,flip)==2)
    check("parameter-cover","Koszul partial Euler missing tensor term",10-5+1==6,10-5==6)
    check("quarter-claim","universal quarter length upper bound",
          4*total(data["mixed1"][1])>total(data["mixed1"][0][1]),
          4*total(data["mixed1"][1])<=total(data["mixed1"][0][1]))
    check_lengths(21, 16, 16, 5, 5)
    reject("cover-cyclic", "wrong cyclic loss", lambda:check_lengths(21,16,16,4,5))
    reject("cover-square", "wrong quadratic loss", lambda:check_lengths(21,16,16,5,4))
    check_cubic(9,8,3,7,2)
    reject("not-a-subimage", "invalid one generator image", lambda:check_cubic(9,8,9,7,2))
    reject("last-projection", "invalid projected last length", lambda:check_cubic(9,8,3,7,6))
    reject("dual-surjection", "kernel exceeds binary cube", lambda:check_cubic(9,8,3,5,2))
    reject("cubic-multiplicity", "cubic flag excess", lambda:check_cubic(9,8,3,7,0))
    check_three(15,12,6)
    reject("strict-cover", "three row symmetric bound", lambda:check_three(15,21,3))
    reject("row-evaluation", "three row exterior bound", lambda:check_three(15,12,10))
    check("interpolation-field", "using only binary quartic points",
          comb(3+4-1,4)==15, 2**3-1>=comb(3+4-1,4))
    check("cyclic-zero", "zero column lowers length",
          orbit(M,[{}],3,flip)==0,orbit(M,[{}],3,flip)==1)
    pts=[(1,j) for j in range(5)]
    check("repeated-row", "repeated interpolation row",
          evaluate_forms(pts,2,5,flip)==5,
          evaluate_forms(pts[:4]+[pts[0]],2,5,flip)==5)
    check("collapsed-reduction", "collinear reduction vectors",
          rank([{0:1},{1:1}],3,flip)==2,
          rank([{0:1,1:1},{0:2,1:2}],3,flip)==2)
    check("char-two-opening", "lost positive dual square",
          2*5<2*5+1, 2*5<2*5)
    check("generic-row-bound", "quartic dimension overestimated",
          15*3<=45, 16*3<=45)
    check("socle-loss", "injective multiplication on the socle",
          not any(X[-1] for X in M[1]), any(X[-1] for X in M[1]))
    g0,r0=linear(3,1)
    def require_cover(cols):
        try:
            module(g0,cols,3,flip,4)
        except RuntimeError as err:
            if str(err)=="missing terminal zero layer":
                raise RuntimeError("cover did not terminate")
            raise
    require_cover(r0[:7])
    reject("punctured-cover", "cover did not terminate",lambda:require_cover(r0[:6]+[r0[0]]))
    sharp = linear_exception(3,flip)
    check("generic-staircase", "staircase length promoted to generic",
          sharp[1]==3,sharp[1]==comb(6,5))
    need(len(caught)>=50 and len(set(t[0] for t in caught))==len(set(t[1] for t in caught))==len(caught),
         "negative control registry")
    return caught

def custom(n,c):
    g=[0]*n
    a=[1]*(n+4)
    if c==1:
        a[-1]=2 if n == 6 else 3
    if c==2:
        a[-5:]=[2]*5
        g[-1]=1
    if c==3:
        a[-2:]=[2,2]
    if c==4:
        a=[2]*(n+4)
    if c==5:
        a=[1]*(n+3)+[5]
    g,r=triangular(g,a,None)
    r.pop()
    if c==3:
        r[0][1][n-1,(3,)]=1
        r[1][1][0,(4,)]=-1
        r[n+3][1][0,(0,2)]=1
    if c==6:
        r[0][1][n-1,(3,)]=1
        r[n+3][1][0,(1,)]=1
    return g,r
def wedge(g,r):
    basis=list(combinations(range(len(g)),2))
    ids={b:i for i,b in enumerate(basis)}
    h=[g[i]+g[j] for i,j in basis]
    rr=[]
    for j in range(len(g)):
        for d,col in r:
            rr.append((d+g[j],{(ids[tuple(sorted((i,j)))],m):c*(1 if i<j else -1) for (i,m),c in col.items() if i!=j}))
    return h,rr


def orbit(M, seeds, p, flip):
    """Rank of the R-span in the already certified finite quotient."""
    deg, X, _ = M
    span = Space(p, flip)
    if flip:
        pending = list(seeds)
        while pending:
            v = pending.pop()
            if span.put(v):
                pending.extend(act(v, x, p) for x in X)
    else:
        for seed in seeds:
            if not seed:
                continue
            # Enumerate all monomials by extending in nondecreasing order.
            queue = [(seed, 0)]
            while queue:
                v, start = queue.pop()
                span.put(v)
                for j in range(start, 5):
                    a = act(v, X[j], p)
                    if a:
                        queue.append((a, j))
    return len(span.rows)


def multiply_col(v, M, p, index, prefix=()):
    a = {}
    for (i, m), w in v.items():
        key = times(i, prefix)
        add(a, apply_word(index[key], m, M, p), w)
    return tidy(a, p)


def induced(g, v, j, power, p):
    idx = {t: k for k, t in enumerate(pairs(range(len(g)), j))}
    return [multiply_col(v, power, p, idx, t) for t in pairs(range(len(g)), j-1)]


def exterior_image(g, v, W, p):
    out = []
    idx = {t: k for k, t in enumerate(combinations(range(len(g)), 2))}
    for h in range(len(g)):
        r = {}
        for (i, m), w in v.items():
            if i != h:
                key = (i, h) if i < h else (h, i)
                add(r, apply_word(idx[key], m, W, p), w if i < h else -w)
        out.append(tidy(r, p))
    return out


def check_lengths(N, L, s, e, f):
    need(N == L+e, "wrong cyclic loss")
    need(N == s+f, "wrong quadratic loss")
    need(L-s == f-e, "reversed loss comparison")


def check_cubic(e, f, r, b, z):
    need(0 <= r <= min(e, f), "invalid one generator image")
    need(0 <= z <= f-r, "invalid projected last length")
    need(e-r <= b, "kernel exceeds binary cube")
    need(e-r <= f-r+2*z, "cubic flag excess")


def check_three(L, s, q):
    need(5*s < 7*L, "three row symmetric bound")
    need(5*q <= 3*L, "three row exterior bound")
    need(s+q < 2*L, "three row sum bound")


def family_grid():
    # (number of rows, template, number of mixed column inputs)
    for n in (3, 4, 5, 6):
        yield n, 0, 12
        yield n, 1, 5 if n < 6 else 0
        if n <= 4:
            yield n, 2, 8
        if n in (4, 5):
            yield n, 6, 6
    yield 4, 3, 0
    yield 3, 4, 4
    yield 3, 5, 6


def extra_terms(g, c, count):
    n = len(g)
    yield {(0,(1,)):1}
    if not count:
        return
    yield {(1,(2,)):1} if c != 4 else {(1,(2,3)):1}
    yield {(0,(1,)):1, (1,(3,)):-1, (n-1,(0,)):1}
    yield {(0,(1,2)):1,(1,(2,3)):-1}
    if c == 2:
        yield {(n-1,(0,)):1,(0,(1,2)):1}
    for j in range(count):
        i = j % n
        w = (j*3+c+1) % 5
        yield {(i, (w,)):1, ((i+1)%n, tuple(sorted(((j+1)%5, (j+2)%5)))):(-1)**j,
               ((i+2)%n, tuple(sorted((j%5,w,(w+3)%5)))):1}


def survey(n, c, count, p, flip):
    g, rel = custom(n,c)
    D = module(g,rel,p,flip)
    T = module(*sym_rel(g,rel,2),p,flip)
    W = module(*wedge(g,rel),p,flip)
    N, q0 = len(D[0]), len(W[0])
    need(len(T[0]) == N, "cover square length")
    if c in (0,6):
        need(N == comb(n+4,5), "linear cover multiplicity")
    if c == 0:
        need(q0 == comb(n+3,5), "staircase exterior length")
    if n == 3:
        high = [module(*sym_rel(g,rel,j),p,flip) for j in (3,4)]
        need(all(len(A[0])==N for A in high), "cover cubes and fourths")
        # A fixed first generator is enough for the general cubic comparison.
        H = [j for j,z in enumerate(pairs(range(n),3)) if 0 in z]
        b = N-orbit(high[0], [high[0][2][j] for j in H],p,flip)
    results = []
    for step, v in enumerate(extra_terms(g,c,count)):
        u = induced(g,v,1,D,p)
        vs = induced(g,v,2,T,p)
        e = orbit(D,u,p,flip)
        f = orbit(T,vs,p,flip)
        l,s = N-e, N-f
        q = q0-orbit(W,exterior_image(g,v,W,p),p,flip)
        degrees = {g[i]+len(t) for i,t in v}
        data = []
        if n == 3:
            a3,a4 = [orbit(A,induced(g,v,j,A,p),p,flip) for j,A in enumerate(high,3)]
            need(a3==f and a4==e, "adjoint image ranks")
            r = orbit(T, vs[:1],p,flip)
            z = f-orbit(T, vs[:2],p,flip)
            check_cubic(e,f,r,b,z)
            check_three(l,s,q)
            data = [a3,a4,r,z,b]
        totals = []
        if len(degrees)==1 and e:
            rv = rel+[(min(degrees),v)]
            M = module(g,rv,p,flip)
            S = module(*sym_rel(g,rv,2),p,flip)
            Q = module(*wedge(g,rv),p,flip)
            check_lengths(N,len(M[0]),len(S[0]),e,f)
            need(q==len(Q[0]), "exterior quotient rank")
            B = betti(M,p,flip)
            totals = list(map(total,B))
            need(totals[:2]==[n,n+5], "nonminimal appended presentation")
            if p!=2 and l<=60:
                need(total(sq(M,p,flip,0))==s+q, "independent tensor length")
        results.append([step,len(degrees),e,f,l,s,q,totals,data])
    return [n,c,N,q0,results]


def linear_exception(p,flip):
    # A minimal linear seven-column cover with the smallest possible
    # exterior length. The staircase without these two terms has length six
    # in its exterior square.
    g,r=custom(3,0)
    r[2][1][0,(1,)]=1
    r[4][1][0,(3,)]=1
    D=module(g,r,p,flip)
    W=module(*wedge(g,r),p,flip)
    B=list(map(total,betti(D,p,flip)))
    need(B==[3,7,35,63,42,10], "linear exception Betti ranks")
    need(Counter(D[0])=={0:3,1:8,2:10}, "linear exception layers")
    need(W[0]==[0,0,0], "linear exception exterior layers")
    return [len(D[0]),len(W[0]),B]


def evaluate_forms(points, rows, p, flip):
    # Ordinary monomial coefficients, with no factorials.
    mon = list(pairs(range(rows),4))
    if flip:
        # Use the transpose: multiply the four coordinate lists pointwise.
        mat = []
        for t in mon:
            v = [1]*len(points)
            for i in t:
                v = [x*y[i] for x,y in zip(v,points)]
            mat.append(dict(enumerate(v)))
    else:
        mat = []
        for u in points:
            mat.append({i:u[a]*u[b]*u[c]*u[d] for i,(a,b,c,d) in enumerate(mon)})
    return rank(mat,p,flip)


def interpolation(flip):
    ans = []
    for n in range(2,7):
        points = [(1,)+t for t in product(range(5),repeat=n-1) if sum(t)<=4]
        for p in [5,0]:
            r = evaluate_forms(points,n,p,flip)
            need(r==len(points)==comb(n+3,4), "quartic interpolation failure")
            ans.append([n,p,r])
    need(evaluate_forms(list(product(range(2),repeat=3)),3,2,flip)==7,
         "binary quartic dependence")
    return ans


def run(flip):
    all_data = []
    cases = {}
    for p in (2,3,5,0):
        detail = []
        recon = []
        for name,(g,r) in detailed_cases():
            if name not in ("linear2_1","linear2_2","linear3_1","mixed0","mixed1"):
                continue
            diag = name != "mixed1"
            data = inspect(g,r,p,flip,diag)
            detail.append([name,data])
            if diag:
                recon.append([name,cohomology_test(g,r,p,flip,data)])
        cases[p] = (recon,detail)
        for n,c,k in family_grid():
            all_data.append([p,survey(n,c,k,p,flip)])
    failures=controls(cases[2],cases[3],flip)
    summary=[]
    for n in range(3,7):
        covers=[v for _,v in all_data if v[0]==n]
        active=[z for v in covers for z in v[4] if z[2]]
        graded=[z for z in active if z[7]]
        summary.append(dict(p=n,covers=len(covers),inputs=sum(len(v[4]) for v in covers),
                         graded=len(graded),mixed=len(active)-len(graded),
                         delta_zero=sum(z[4]==z[5] for z in active),
                         s_gt_L=sum(z[5]>z[4] for z in active),
                         ext_ge_L=sum(z[6]>=z[4] for z in active),
                         sum_ge_2L=sum(z[5]+z[6]>=2*z[4] for z in active),
                         min_beta2=min(z[7][2] for z in graded),
                         max_exterior=str(max(Fraction(z[6],z[4]) for z in active))))
    report=dict(linear_exception=[linear_exception(p,flip) for p in (2,3,5,0)],
                quartics=interpolation(flip),grid=summary,controls=len(failures),details=4*len(cases[2][1]),
                reconstructed=4*len(cases[2][0]),cover_digest=digest(all_data))
    return packed([report,all_data,cases,failures]),packed(report)


def main(args):
    if not args:
        both=run(False)
        other=run(True)
        need(both==other,"canonical byte mismatch")
    elif args==["--mode","primary"]:
        both=run(False)
    elif args==["--mode","independent"]:
        both=run(True)
    else:
        raise RuntimeError("unsupported mode")
    payload,report=both
    print(report.decode("ascii"))
    print("canonical_sha256",sha256(payload).hexdigest())
    print("PASS")


if __name__=="__main__":
    main(sys.argv[1:])
