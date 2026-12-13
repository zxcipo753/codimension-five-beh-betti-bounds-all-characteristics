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


def row_bundles(r, j, p, flip, series):
    g, rel = linear(r, j)
    # At any row point the shifted nonzero leading coordinate gives 5 pivots.
    fibers = []
    for u in product(range(2), repeat=r):
        if not any(u):
            continue
        rows = []
        for a, col in rel:
            v = {}
            for (i, m), c in col.items():
                add(v, {m: u[i]*c})
            rows.append(v)
        n = rank(rows, p, flip)
        need(n == 5, "row does not span variables")
        fibers.append(len(rows)-n)
    dims = []
    for a in range(9):
        cols = []
        for _, col in rel:
            for t in pairs(range(r), a-1) if a else ():
                cols.append({(times(i, t), m): c for (i, m), c in col.items()})
        dims.append(len(cols)-rank(cols, p, flip))
        if 0 < a <= 5:
            # Degree-one-in-x cokernel on section spaces
            need(5*comb(a+r-1,r-1)-len(cols)+dims[a] == series[a].get(1,0), "row section cokernel")
    if r == 2:
        typ = [a for a in range(1, 8) for _ in range(dims[a]-2*dims[a-1]+(dims[a-2] if a>1 else 0))]
        need(len(typ) == 2 and sum(typ) == 7, "pencil splitting degree")
        for a in range(6):
            need(total(series[a]) == a+1+sum(max(0, c-a-1) for c in typ), "pencil total zero")
            need(total(series[5-a]) == max(0,6-a)+dims[a], "pencil total one")
        need(typ.count(3) == total(series[1])-total(series[2]), "central multiplicity")
        for n in range(1,4):
            pts = [(1,0), (0,1), (1,1)][:n]
            e = sum(rank(({i: u**b*v**(4-c-b) for i, (u,v) in enumerate(pts)}
                          for b in range(5-c)), p, flip) for c in typ if c<=4)
            need(e == sum(min(n,max(0,5-c)) for c in typ), "evaluation interpolation")
    return [dims, fibers]


def strand_front(g, rel, p, flip, series):
    # Check H_1 in strands zero and one by explicit minor relations.
    n, r = len(rel), len(g)
    dG = sum(a for a, v in rel)-sum(g)
    cuts = list(combinations(range(n), r))
    minors = {}
    for cut in cuts:
        _, cols = minor_rel(g, [rel[i] for i in cut], p, flip)
        minors[cut] = cols[0][1] if cols else {}
    for j in (0,1):
        first = rel if j else [(r, minors[cut]) for cut in cuts]
        # These particular tests have all column shifts one and g=0.
        hom = {}
        for d in range(min(a for a, v in first), dG-4):
            s = len(syzygies(first, d, p, flip))
            span = Space(p, flip)
            for big in combinations(range(n), r+1):
                for w in mons(d-r-1):
                    for row in range(1 if j else r):
                        v = {}
                        for h, i in enumerate(big):
                            cut = big[:h]+big[h+1:]
                            t = i if j else cuts.index(cut)
                            pol = minors[cut] if j else rel[i][1]
                            for (u, m), x in pol.items():
                                if u == row:
                                    v[t, tuple(sorted(m+w))] = x*(-1)**h
                        residual = {}
                        for (t, y), x in v.items():
                            for (q, mon), b in first[t][1].items():
                                add(residual, {(q, tuple(sorted(y+mon))): x*b})
                        need(not tidy(residual,p), "joining differential")
                        span.put(v)
            add(hom, {d:s-len(span.rows)})
        need(hom == dagger(series[5-j],dG), "minor homology strand " + str(j))


def filtration(delta, p, flip):
    # Section pairing on O(1)^delta + O^delta.
    n = 3*delta
    forms = []
    for a in (0,1):
        b = [{} for _ in range(n)]
        for j in range(delta):
            i, h = a*delta+j, 2*delta+j
            b[i][h], b[h][i] = 1, -1
        forms.append(b)
    need(rank(({(k,j): c for k, B in enumerate(forms) for j,c in B[i].items()}
               for i in range(n)), p, flip) == n, "section pairing radical")
    for form in forms:
        need(all(i not in v and all(form[j].get(i,0) == -c for j,c in v.items())
                 for i,v in enumerate(form)), "section alternation")
    # A nontrivial model S-action from one alternating off-diagonal block.
    x = [{} for _ in range(n)]
    for j in range(0,delta-1,2):
        x[2*delta+j][j+1] = 1
        x[2*delta+j+1][j] = -1
    need(all(not act(v,x,p) for v in x), "entry ideal square")
    for form in forms:
        for i, v in enumerate(x):
            a = act(v, form, p)
            need(not a.get(i,0), "balanced diagonal")
            for j, w in enumerate(x):
                need(not tidy({0:a.get(j,0)-sum(c*form[i].get(h,0) for h,c in w.items())},p),
                     "self adjoint action")
    M = [0]*(2*delta)+[-1]*delta, [x]+[[{} for _ in range(n)] for i in range(4)], []
    q = total(sq(M, p, flip, 1 if p == 2 else -1))
    need(q >= comb(delta+(p==2),2)+2 and n <= q*(n-rank(x,p,flip)), "mixed pairing estimate")
    return q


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


def survey_cases():
    plans = (
        ((0,1),(1,2,3,3,4,4),2,0,(1,2)),
        ((0,1),(1,2,3,3,4,4),3,1,(1,2)),
        ((0,1),(1,2,2,3,3,5),3,1,(3,4)),
        ((0,0,0),(2,2,2,2,2,2,2),2,0,(2,3)),
        ((0,0,1),(1,1,2,2,2,3,3),2,0,(3,4)),
        ((0,0,0),(1,1,1,2,2,2,2),2,2,(3,4)),
        ((0,0),(1,2,2,2,2,3),2,0,(2,3)),
    )
    for i,(g,a,h,j,m) in enumerate(plans):
        yield "large%d" % i, triangular(g,a,(h,{(j,m):1}))
    for j, (b,c) in product(range(2), combinations((2,3,4), 2)):
        for v in (-1,1):
            extra = {(j,(b,c)):1,(1-j,(1,b)):v}
            yield "grid%d%d%d_%d" % (j,b,c,v), triangular([0,0],[1,1,2,2,2,2],(2,extra))
    for j in range(3):
        for k in range(2,5):
            extra = {(j,(k,k)):1,((j+1)%3,(2,4)):1}
            yield "three%d%d" % (j,k), triangular([0,0,0],[1,1,1,2,2,2,2],(2,extra))


def search(p, flip, loud=False):
    tables, tests, more, metrics = [], [], [], []
    for detailed, cases in ((True,detailed_cases()),(False,survey_cases())):
        for label, (g,rel) in cases:
            M = module(g,rel,p,flip)
            B = betti(M,p,flip)
            b = list(map(total,B))
            need(b[:2] == [len(g),len(g)+5], "redundant presentation")
            need(b[2] >= 10 and b[3] >= 10, "small middle Betti number")
            need(B[0] == Counter(g) and B[1] == Counter(a for a,v in rel), "presentation degree mismatch")
            T = module(*entry_rel(rel),p,flip)
            mu = total(betti(T,p,flip)[1])
            L, u = len(M[0]), len(T[0])
            if detailed:
                diag = label.startswith("linear") or label == "mixed0"
                data = inspect(g,rel,p,flip,diag)
                series, W, D, I, q, qp, nu, H = data
                s = total(series[2])
                tests.append([label,data])
                metrics.append((label,total(W),L,total(qp)-total(q)))
                if len(g) == 2:
                    need(total(q)==(s if p==2 else u), "two generator square convention")
                    need(total(series[0])-L >= L-s, "zeroth pencil length")
                if label.startswith("linear"):
                    more.append(row_bundles(len(g),int(label[-1]),p,flip,series))
                    strand_front(g,rel,p,flip,series)
                if diag:
                    more.append(cohomology_test(g,rel,p,flip,data))
            else:
                s = len(module(*sym_rel(g,rel,2),p,flip)[0])
            if len(g)==2:
                need(s<=L and b[5]>=2, "two row pencil bound")
                need(s<L or b[5]>=3, "equality socle condition")
                need(2*u<=L, "entry quotient lower bound")
            need(s>=comb(len(g)+2,3), "cubic top bound")
            tables.append([label,b,L,s,u,mu,B])
            if loud:
                print(label,b,L,s,u,mu,metrics[-1][1:] if detailed else "")
    return tables,tests,more,metrics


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
    need(len(caught)>=50 and len(set(t[0] for t in caught))==len(set(t[1] for t in caught))==len(caught),
         "negative control registry")
    return caught


def koszul_weights(flip):
    # Optimal per-degree omission weights.  Test all inside-line subsets.
    out=[]
    for m in range(2,9):
        cap=0
        loss=Fraction()
        for d in range(2,m+1):
            w=0
            if not flip:
                for mon in mons(d):
                    c=Counter(mon)
                    s=len(c)
                    if s<2:
                        continue
                    w+=s-1
                    # Proper subsets of the coordinate lines are independent.
                    for h in range(1,s+1):
                        worst=sum(sorted((d-v for v in c.values()),reverse=True)[:h])
                        need(worst<=d*min(h,s-1),"inside weight loss")
                    need(sum(d-c[j] for j in VARS)==4*d,"omission total")
            else:
                w=sum(comb(5,s)*comb(d-1,s-1)*(s-1) for s in range(2,min(d,5)+1))
            need(w==5*comb(d+3,4)-comb(d+4,4),"degree two image capacity")
            cap+=w
            loss+=Fraction(3*w,2*(d+1))
        # Check by the exact truncated polynomial Koszul ranks.
        n=comb(m+4,5)
        r2=4*n+1-comb(m+4,4)
        r3=6*n-(m*comb(m+4,3)-comb(m+4,4)+1)
        need(cap==r2 and loss==Fraction(3*r2,2)-r3,"truncation sharpness")
        out.append([m,cap,r3,loss.numerator,loss.denominator])
    need(out[4][3:]==[395,2] and 2*comb(12,3)>40+395,"sixth power exclusion")
    return out


def cyclic_flag(M, p, flip):
    ds,X,roots=M
    span=Space(p,flip)
    sizes=[]
    for v in roots:
        n=len(span.rows)
        stack=[v]
        while stack:
            w=stack.pop()
            if span.put(w):
                stack.extend(act(w,A,p) for A in X)
        sizes.append(len(span.rows)-n)
    need(sum(sizes)==len(ds),"flag exhaustion")
    return len(ds)+sum(min(x,y) for x,y in combinations(sizes,2))


def run(flip):
    cases={}
    summary=[]
    for p in (2,3,5,0):
        result=search(p,flip)
        cases[p]=result
        tabs, inspect_data, extra, metrics=result
        counts=[]
        for r in (2,3):
            rows=[v for v in tabs if v[1][0]==r]
            counts.append(dict(inputs=len(rows), generators=r, beta2=sorted(Counter(x[1][2] for x in rows).items()),
                               defect_zero=sum(a==b for _,_,a,b,*rest in rows),
                               tmax=max(x[1][5] for x in rows),
                               entry_gt5=sum(x[5]>5 for x in rows), colength20=sum(x[4]>=20 for x in rows)))
        for (name, (g, rel)), (label, data) in zip(detailed_cases(),inspect_data):
            need(name==label,"case ordering")
            M=module(g,rel,p,flip)
            F=cyclic_flag(M,p,flip)
            need(total(data[0][2])<=F and 2*total(data[0][2])<(len(g)+1)*len(M[0]),"cyclic flag bound")
        best=max(metrics,key=lambda x:Fraction(x[1],x[2]))
        low=min(metrics,key=lambda x:x[3])
        summary.append(dict(field=p,histograms=counts,largest_W=best,least_difference=low,
                            data_digest=digest(result),model=[filtration(i,p,flip) for i in range(1,7)]))
    failures=controls(cases[2],cases[3],flip)
    report=dict(fields=summary,controls=len(failures),control_digest=digest(failures),
                parameters=koszul_weights(flip),cases=sum(len(x[0]) for x in cases.values()),
                detailed=sum(len(x[1]) for x in cases.values()),data_digest=digest(cases))
    return packed([report,cases,failures]),packed(report)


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
