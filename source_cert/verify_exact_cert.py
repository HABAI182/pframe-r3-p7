"""Independent rigorous verifier for exact 3-point p-frame certificates.

usage: verify_exact_cert.py cert.json [out.json] [processes]
Shares no code with the generator.  Arithmetic: exact rationals / integers (FLINT) and Arb balls; no floating point decision.
(floats are used only to guess multipliers, which are then checked in integer arithmetic).

Claim proved:  for all unit x,y,z in R^m
  (|x.y|^p+|y.z|^p+|x.z|^p)/3 >= L + K_z(x,y) + K_x(y,z) + K_y(z,x),   K_z(x,y) = sum_k phi_k(|x.z|)^T A_k phi_k(|y.z|) Q_k,  A_k >= 0,
hence int int |x.y|^p dmu dmu >= L for every probability measure mu, and the listed configuration has energy exactly L.
Checks: (1) configuration energy = L exactly; (2) A_k >= 0; (3) slack and gradients at contacts are exactly 0;
(4) local convexity/monotonicity boxes around contacts; (5) branch and bound on the rest of {0<=U<=V<=T<=1, D>=0}, both sign sectors.
"""
import sys, json, time, itertools, math, os
os.environ["OPENBLAS_NUM_THREADS"] = "1"          # must precede any numpy import (workers)
from concurrent.futures import ProcessPoolExecutor, as_completed   # raises if a worker dies
from fractions import Fraction as Fr
from flint import fmpq, fmpz, fmpq_poly, fmpz_mat, arb, arb_mat, ctx, fmpq_mpoly_ctx, Ordering
ctx.prec = 4000
R3 = fmpq_mpoly_ctx.get(("U", "V", "T"), Ordering.lex)
Uv, Vv, Tv = R3.gens()

# ---------- number field ----------
class NF:
    def __init__(s, mod, approx):
        s.mod = fmpq_poly([fmpq(*map(int, z.split("/"))) if "/" in z else fmpq(int(z)) for z in mod]); s.d = s.mod.degree()
        lo, hi = approx; f = lambda x: s.mod(x); assert f(lo) * f(hi) < 0
        for _ in range(4100):                      # bisection: rigorous isolating interval
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0: hi = mid
            else: lo = mid
        s.x = arb(lo).union(arb(hi)); s.pw = [arb(1)]
        for _ in range(s.d - 1): s.pw.append(s.pw[-1] * s.x)
    def el(s, c): return fmpq_poly([c]) if isinstance(c, (int, fmpq)) else fmpq_poly(c)
    def mul(s, a, b): return a * b % s.mod
    def arb(s, a): return sum((arb(a[i]) * s.pw[i] for i in range(s.d)), arb(0))
    def pow(s, a, n):
        r = fmpq_poly([1])
        for _ in range(n): r = s.mul(r, a)
        return r
def parse(v): return fmpq_poly([fmpq(*map(int, z.split("/"))) if "/" in z else fmpq(int(z)) for z in v])
def iszero(a): return a.degree() < 0

# ---------- (1) configurations with exact integer / golden coordinates ----------
def configuration(m):
    """Two lists of vectors with coordinates a+b*sqrt5 as pairs of rationals (b=0 for root systems)."""
    S = (1, -1); I = itertools.product
    if m == 3:
        g = (Fr(1, 2), Fr(1, 2)); h = (Fr(-1, 2), Fr(1, 2)); o = (Fr(1), Fr(0)); z = (Fr(0), Fr(0)); n = lambda s, a: (s * a[0], s * a[1])
        ico = [(z, o, n(s, g)) for s in S] + [(o, n(s, g), z) for s in S] + [(n(s, g), z, o) for s in S]
        dod = [(o, n(a, o), n(b, o)) for a in S for b in S] + [(z, g, n(s, h)) for s in S] + [(g, n(s, h), z) for s in S] + [(n(s, h), z, g) for s in S]
        return ico, dod
    D8 = [tuple(a if k == i else b if k == j else 0 for k in range(8)) for i in range(8) for j in range(i + 1, 8) for a in S for b in S]
    E8 = [tuple(2 * x for x in v) for v in D8] + [v for v in I(S, repeat=8) if math.prod(v) == 1]      # scaled by 2: norm^2 = 8
    dot = lambda a, b: sum(x * y for x, y in zip(a, b)); r = E8[0]; r2 = next(v for v in E8 if dot(v, r) == -4)
    perp = [r] if m == 7 else [r, r2]
    roots = [v for v in E8 if all(dot(v, q) == 0 for q in perp)]
    mins = [v for v in E8 if dot(v, r) == 4 and all(dot(v, q) == 0 for q in perp[1:])]
    def proj(v):                                                  # orthogonal projection onto perp of r (and r2)
        if m == 7: c = Fr(dot(v, r), 8); return tuple(Fr(x) - c * y for x, y in zip(v, r))
        a, b = dot(v, r), dot(v, r2); G = 48                      # Gram [[8,-4],[-4,8]], inverse [[8,4],[4,8]]/48
        c1, c2 = Fr(8 * a + 4 * b, G), Fr(4 * a + 8 * b, G); return tuple(Fr(x) - c1 * y - c2 * z for x, y, z in zip(v, r, r2))
    out = []
    for fam in (roots, [proj(v) for v in mins]):
        L = []
        for v in fam:
            v = tuple(Fr(x) for x in v)
            if tuple(-x for x in v) not in L and v not in L: L.append(v)
        out.append([tuple((x, Fr(0)) for x in v) for v in L])
    return out
def check_configuration(c, F, L, w, vals):
    m, p = c["m"], c["p"]; O = configuration(m)
    mul = lambda a, b: (a[0] * b[0] + 5 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def dot(x, y):
        s = (Fr(0), Fr(0))
        for a, b in zip(x, y): q = mul(a, b); s = (s[0] + q[0], s[1] + q[1])
        return s
    sizes = [len(o) for o in O]; assert sizes == {3: [6, 10], 7: [63, 28], 6: [36, 27]}[m], sizes
    q = lambda f: fmpq(f.numerator, f.denominator)
    s5 = None
    if m == 3: s5 = fmpq_poly([fmpq(-5, 2), 0, fmpq(15, 2)]); assert iszero(F.mul(s5, s5) - 5) and F.arb(s5) > 0
    emb = lambda a: fmpq_poly([q(a[0])]) + (s5 * q(a[1]) if m == 3 else 0)
    sq = [(v, F.mul(v, v)) for v in vals]; E = fmpq_poly([0]); cache = {}
    for a in (0, 1):
        for b in (0, 1):
            cnt = {}; 
            for x in O[a]:
                nx = dot(x, x)
                for y in O[b]: k = (dot(x, y), nx, dot(y, y)); cnt[k] = cnt.get(k, 0) + 1
            tot = fmpq_poly([0])
            for (d, nx, ny), n in cnt.items():
                num, den = emb(mul(d, d)), emb(mul(nx, ny)); hit = [v for v, v2 in sq if iszero(F.mul(v2, den) - num)]
                assert len(hit) == 1; tot += F.pow(hit[0], p) * n     # |cos| identified exactly
            E += F.mul(F.mul(w[a], w[b]), tot) / (sizes[a] * sizes[b])
    assert iszero(w[0] + w[1] - 1) and F.arb(w[0]) > 0 and F.arb(w[1]) > 0
    assert iszero(E - L); return sizes

# ---------- polynomials ----------
def zonal(k, m, a, b, c):
    t = c - a * b; w = (1 - a * a) * (1 - b * b); P0, P1 = R3.constant(1), t
    if k == 0: return P0
    for j in range(1, k): P0, P1 = P1, ((2 * j + m - 3) * t * P1 - j * w * P0) / fmpq(j + m - 3)
    return P1
def phis(k, d, a):
    x = 2 * a - 1; c = [R3.constant(1), x]
    for _ in range(d): c.append(2 * x * c[-1] - c[-2])
    return [a * z if k % 2 else z for z in c[:d + 1]]
def build(cert, F):
    """Returns blocks check data and slack polynomials S[sg][e] with S = sum_e S_e theta^e."""
    m, p, L = cert["m"], cert["p"], parse(cert["L"]); As = []; minpiv = []
    for k in range(cert["K"] + 1):
        q = cert["degrees"][k] + 1; piv = cert["kernel_pivots"][k]; ker = [[parse(z) for z in v] for v in cert["kernels"][k]]; free = [j for j in range(q) if j not in piv]; n = len(free)
        up = [parse(z) for z in cert["blocks_upper"][k]]; B = [[None] * n for _ in range(n)]; it = iter(up)
        for x in range(n):
            for y in range(x, n): B[x][y] = B[y][x] = next(it)
        # Cholesky (LDL^T) in ball arithmetic: rigorous positive definiteness of B
        M = [[F.arb(z) for z in r] for r in B]; mp = None
        for i in range(n):
            pv = M[i][i]; assert pv > 0, f"block {k} pivot {i} not positive"; mp = pv if mp is None or bool(pv < mp) else mp
            for a in range(i + 1, n):
                f = M[a][i] / pv
                for b_ in range(i, n): M[a][b_] -= f * M[i][b_]
        minpiv.append(float(mp.mid()))
        N = [[fmpq_poly([0])] * n for _ in range(q)]
        for c, j in enumerate(free):
            N[j][c] = fmpq_poly([1])
            for r, pj in enumerate(piv): N[pj][c] = -ker[r][j]
        NB = [[sum((F.mul(N[i][a], B[a][c]) for a in range(n) if not iszero(N[i][a])), fmpq_poly([0])) for c in range(n)] for i in range(q)]
        As.append([[sum((F.mul(NB[i][a], N[j][a]) for a in range(n) if not iszero(N[j][a])), fmpq_poly([0])) for j in range(q)] for i in range(q)])
    S = {}
    for sg in (1, -1):
        comp = []
        for e in range(F.d):
            g = R3.constant(0)
            for k, A in enumerate(As):
                q = len(A); fa, fb = phis(k, q - 1, Uv), phis(k, q - 1, Vv); h = R3.constant(0)
                for i in range(q): h += fa[i] * sum((fb[j] * A[i][j][e] for j in range(q)), R3.constant(0))
                g += h * zonal(k, m, Uv, Vv, sg * Tv)
            comp.append(g)
        out = []
        for e, g in enumerate(comp):
            s = g + g.compose(Vv, Tv, Uv) + g.compose(Tv, Uv, Vv); f = (Uv ** p + Vv ** p + Tv ** p) / fmpq(3) if e == 0 else R3.constant(0)
            s = f - L[e] - s; assert s == s.compose(Vv, Uv, Tv) == s.compose(Vv, Tv, Uv), "symmetry"; out.append(s)
        S[sg] = out
    return S, minpiv
def Dpoly(sg): return 1 + 2 * sg * Uv * Vv * Tv - Uv ** 2 - Vv ** 2 - Tv ** 2
def evalF(polys, pt, F, n):
    """Exact value in F of sum_e polys[e](pt) theta^e."""
    pw = []
    for x in pt:
        L = [fmpq_poly([1])]
        for _ in range(n): L.append(F.mul(L[-1], x))
        pw.append(L)
    r = fmpq_poly([0]); uv = {}
    for e, P in enumerate(polys):
        th = fmpq_poly([0] * e + [1])
        inner = {}
        for (a, b, c), z in P.to_dict().items(): inner.setdefault((a, b), []).append((c, z))
        s = fmpq_poly([0])
        for (a, b), L in inner.items():
            t = fmpq_poly([0])
            for c, z in L: t += pw[2][c] * z
            if (a, b) not in uv: uv[(a, b)] = F.mul(pw[0][a], pw[1][b])
            s += F.mul(t, uv[(a, b)])
        r += F.mul(s, th)
    return r

# ---------- integer Taylor models ----------
SH = 128           # fixed point bits of the coefficients
class IntPoly:
    """Integer tensor A (n^3) with |2^SH * coefficient - A| <= 1 for every monomial with all exponents < n."""
    def __init__(s, polys, F, n):
        acc = {}
        for e, P in enumerate(polys):
            for k, z in P.to_dict().items(): acc.setdefault(tuple(int(i) for i in k), {})[e] = z
        assert all(max(k) < n for k in acc); s.n = n; ent = [0] * n ** 3
        for (a, b, c), v in acc.items():
            x = sum((arb(z) * F.pw[e] for e, z in v.items()), arb(0)) * (arb(2) ** SH); r = x.mid().floor().unique_fmpz() if x.mid().floor().rad() == 0 else None
            r = int(r); assert abs(x - r) < 1.01; ent[(a * n + b) * n + c] = r
        s.init(ent)
    def init(s, ent): s.ent = ent; s.M = fmpz_mat(s.n, s.n ** 2, ent)
    @property
    def err(s): return 2 * s.n ** 3                     # units 2^-SH on [0,1]^3 (each coefficient error < 1.01 < 2)
    def shift(s, C, R, j):
        """Tensor of coefficients in xi of A((C+R xi)/2^j), scaled by 2^(3 j (n-1))."""
        n = s.n; X = s.M
        for ax in range(3):
            c, r = C[ax], R[ax]; W = [0] * (n * n)       # W[l][a] = binom(a,l) c^(a-l) r^l 2^(j(n-1-a))
            for a in range(n):
                for l in range(a + 1): W[l * n + a] = (math.comb(a, l) * c ** (a - l) * r ** l) << (j * (n - 1 - a))
            Y = (fmpz_mat(n, n, W) * X).transpose()       # rows (b,c), columns l
            X = fmpz_mat(n, n * n, Y.entries())           # rotate axes: next axis first, l last
        return X                                          # index (l1; l2, l3) after three rotations
def Dshift(sg, C, R, j):
    """Coefficients of 2^(3j) D in xi: dict."""
    c1, c2, c3 = C; r1, r2, r3 = R; q = 1 << j; g = 2 * sg
    return {(0, 0, 0): q ** 3 + g * c1 * c2 * c3 - q * (c1 * c1 + c2 * c2 + c3 * c3), (1, 0, 0): r1 * (g * c2 * c3 - 2 * q * c1), (0, 1, 0): r2 * (g * c1 * c3 - 2 * q * c2), (0, 0, 1): r3 * (g * c1 * c2 - 2 * q * c3),
            (2, 0, 0): -q * r1 * r1, (0, 2, 0): -q * r2 * r2, (0, 0, 2): -q * r3 * r3, (1, 1, 0): g * r1 * r2 * c3, (1, 0, 1): g * r1 * c2 * r3, (0, 1, 1): g * c1 * r2 * r3, (1, 1, 1): g * r1 * r2 * r3}
def pd3(H):
    """Exact positive definiteness of a symmetric integer matrix (Sylvester)."""
    n = len(H)
    if n == 0: return True
    if H[0][0] <= 0: return False
    if n == 1: return True
    if H[0][0] * H[1][1] - H[0][1] ** 2 <= 0: return False
    if n == 2: return True
    a, b, c = H; return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]) > 0
def small(x, sh): return float(x >> sh) if sh > 0 else float(x)

E1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
def quad_lower(a0, g, H, rest):
    """Rigorous integer lower bound on [-1,1]^3 of a0 + g.x + x^T H x / 2 - rest (ints; H symmetric), times 2^20."""
    import numpy as np
    best = (a0 - sum(map(abs, g)) - sum(abs(H[i][j]) for i in range(3) for j in range(3)) // 2 - 1 - rest) << 20
    if best > 0: return best
    sh = max(max(abs(x) for x in g), max(abs(H[i][j]) for i in range(3) for j in range(3)), 1).bit_length() - 60
    Hf = np.array([[small(z, sh) for z in r] for r in H]); gf = np.array([small(z, sh) for z in g]); ev = np.linalg.eigvalsh(Hf); nm = abs(Hf).max() + 1e-300
    dl = max(0.0, -ev[0] + 1e-9 * nm); dI = (int(dl) + 1) << sh if sh > 0 else int(dl) + 1
    if dl == 0 and pd3(H): dI = 0
    Hs = [[H[i][j] + (dI if i == j else 0) for j in range(3)] for i in range(3)]
    if not pd3(Hs): return best
    Hsf = Hf + np.eye(3) * (dl if dI else 0); x = np.zeros(3)     # box constrained convex minimiser, coordinate descent
    for _ in range(60):
        for i in range(3): x[i] = min(1, max(-1, -(gf[i] + Hsf[i] @ x - Hsf[i, i] * x[i]) / Hsf[i, i]))
    X = [round(float(z) * 1024) for z in x]                       # x0 = X/1024
    Hx = [sum(Hs[i][j] * X[j] for j in range(3)) for i in range(3)]
    # convexity: q(x) >= q(x0) + (g+Hs x0).(x-x0);  all scaled by 2^20 (times 2 for the half)
    q2 = 2 * (a0 << 20) + 2 * sum(g[i] * X[i] for i in range(3)) * 1024 + sum(X[i] * Hx[i] for i in range(3))
    for i in range(3):
        G = g[i] * 1024 + Hx[i]; q2 += -2 * abs(G) * 1024 - 2 * G * X[i]
    q2 -= (3 * dI) << 20                                          # -dI |x|^2/2 >= -3 dI/2
    return max(best, q2 // 2 - (rest << 20))

def box_bound(P, sg, C, R, j, want=None):
    """True if S >= lam*D with lam >= 0 on the box is certified."""
    n = P.n; X = P.shift(C, R, j); ent = [int(z) for z in X.entries()]; sc = 3 * j * (n - 1); ix = lambda a, b, c: (a * n + b) * n + c
    err = P.err << sc; a0 = ent[0]; g = [ent[ix(*e)] for e in E1]
    H = [[ent[ix(*[E1[i][t] + E1[k][t] for t in range(3)])] * (2 if i == k else 1) for k in range(3)] for i in range(3)]
    low = {0, *(ix(*e) for e in E1), *(ix(*[E1[i][t] + E1[k][t] for t in range(3)]) for i in range(3) for k in range(3))}; i111 = ix(1, 1, 1)
    tot = sum(map(abs, ent)); rest = tot - sum(abs(ent[i]) for i in low) + err
    if quad_lower(a0, g, H, rest) > 0: return 1
    Dc = Dshift(sg, C, R, j); mD = sum(abs(v) for k, v in Dc.items() if k != (0, 0, 0)); d0 = Dc[(0, 0, 0)]
    if d0 - mD > 0: return 0                                      # interior box: a multiplier cannot help much
    import numpy as np
    un = SH + sc - 3 * j                                          # D in the same units is Dc << un
    sD = 2.0 ** (-3 * j); sS = lambda z: small(z, sc) * 2.0 ** (-SH)
    gd = np.array([float(Dc[e]) for e in E1]) * sD; nd = np.linalg.norm(gd)
    if nd == 0: return 0
    hd = np.array([[Dc[tuple(E1[i][t] + E1[k][t] for t in range(3))] * (2 if i == k else 1) for k in range(3)] for i in range(3)], float) * sD
    gs = np.array([sS(z) for z in g]); hs = np.array([[sS(z) for z in r] for r in H]); u = gd / nd; D0 = float(d0) * sD
    # guess: multiplier mu(xi) = l0 + l.xi that decouples normal and tangential directions; validity is checked below in integers
    l0 = gs @ u / nd
    for eta in (0.1, 0.0, None):
        l = np.zeros(3)
        if eta is not None:
            for _ in range(3):
                W = hs - l0 * hd; Wn = W @ u; nn = Wn @ u; l = (Wn - nn * u) / nd + (min(nn - eta * abs(W).max(), 0) / 2 / nd) * u; l0 = (gs @ u - D0 * (l @ u)) / nd
        if not l0 > 0: continue
        if abs(l).sum() > l0: l *= 0.999 * l0 / abs(l).sum()
        mu = [int(z * 2.0 ** 60) for z in (l0, *l)]
        if mu[0] < sum(map(abs, mu[1:])): continue                # mu >= 0 on the box
        mD = {}
        for t, z in zip(((0, 0, 0), *E1), mu):
            if z:
                for k, v in Dc.items(): q = (k[0] + t[0], k[1] + t[1], k[2] + t[2]); mD[q] = mD.get(q, 0) + z * v
        mD = {k: v << (un - 60) for k, v in mD.items()}; rest2 = rest; get = lambda k: mD.get(k, 0)
        for k, v in mD.items():
            i = ix(*k)
            if i not in low: rest2 += abs(ent[i] - v) - abs(ent[i])
        kk = lambda i, k: tuple(E1[i][t] + E1[k][t] for t in range(3))
        if quad_lower(a0 - get((0, 0, 0)), [x - get(e) for x, e in zip(g, E1)], [[H[i][k] - get(kk(i, k)) * (2 if i == k else 1) for k in range(3)] for i in range(3)], rest2) > 0: return 2
    return 0

# ---------- (4) contact neighbourhoods ----------
def contact_box(cn, F, S, n, sg):
    """Largest dyadic box around the contact on which S>=0 (inside D>=0) is certified by first/second order conditions."""
    pt = [parse(z) for z in cn[:3]]; D = Dpoly(sg); T0 = time.time()
    val = evalF(S[sg], pt, F, n); assert iszero(val), "slack not exactly zero at contact"
    grad = [evalF([P.derivative(i) for P in S[sg]], pt, F, n) for i in range(3)]; Dv = evalF([D], pt, F, 3); dD = [evalF([D.derivative(i)], pt, F, 3) for i in range(3)]
    Z = [i for i in range(3) if iszero(pt[i])]; N = [i for i in range(3) if i not in Z]; ap = [F.arb(x) for x in pt]; info = dict(contact=[round(float(a.mid()), 6) if a != 0 else 0.0 for a in ap], sector=sg)
    corner = all(iszero(x - 1) for x in pt); lam = fmpq_poly([0])
    if corner: assert iszero(Dv); info["type"] = "coincident"; assert all(F.arb(g) < 0 for g in grad)
    elif iszero(Dv):
        info["type"] = "coplanar"; pv = next(i for i in N if not iszero(dD[i])); g, u, v = dD[pv].xgcd(F.mod); lam = F.mul(grad[pv], u / g[0] % F.mod); assert F.arb(lam) > 0
    else: assert F.arb(Dv) > 0; info["type"] = "interior"
    g0 = [grad[i] - F.mul(lam, dD[i]) for i in range(3)]
    if not corner:
        assert all(iszero(g0[i]) for i in N), "gradient not exactly zero"
        assert all(iszero(g0[i]) or F.arb(g0[i]) > 0 for i in Z), "negative one-sided slope"
        info["slopes"] = [float(F.arb(g0[i]).mid()) for i in Z]
    info["lambda"] = float(F.arb(lam).mid()) if not iszero(lam) else 0.0
    opts = [(0, 0, 0)]
    if info["type"] == "coplanar":                                # rational l in the multiplier lam + l.(x - contact)
        import numpy as np
        X_ = (Uv, Vv, Tv); fl = lambda z: float(F.arb(z).mid()); Hs = np.array([[fl(evalF([P.derivative(i).derivative(k) for P in S[sg]], pt, F, n)) if i <= k else 0 for k in range(3)] for i in range(3)]); Hs = Hs + np.triu(Hs, 1).T
        HD = np.array([[fl(evalF([D.derivative(i).derivative(k)], pt, F, 3)) for k in range(3)] for i in range(3)]); gd = np.array([fl(z) for z in dD]); nd = np.linalg.norm(gd); u_ = gd / nd
        W_ = Hs - info["lambda"] * HD; Wn = W_ @ u_; nn = Wn @ u_; opts = []
        for eta in (0.01, 0.1, 1.0, 5.0, 20.0): l_ = (Wn - nn * u_) / nd + min(nn - eta, 0) / 2 / nd * u_; opts.append(tuple(fmpq(round(float(z) * 4096), 4096) for z in l_))
        opts = list(dict.fromkeys(opts))
    pre = {}
    for e in range(3, 24):
        for cD in opts:
            if cD not in pre:
                lc = sum((pt[i] * cD[i] for i in range(3)), fmpq_poly([0])); lx = sum((cD[i] * X_[i] for i in range(3)), R3.constant(0)) if any(cD) else R3.constant(0)
                pre[cD] = IntPoly([S[sg][i] - D * (lam[i] - lc[i]) - (lx * D if i == 0 else 0) for i in range(F.d)], F, n)
            J = 26; q = 1 << J; lo, hi = [], []
            for a in ap:
                c = round(float(a.mid()) * q); l, h = max(0, c - (q >> e)), min(q, c + (q >> e)); lo.append(l - (l + h) % 2 if l > 0 else l); hi.append(h)
                if (lo[-1] + hi[-1]) % 2: hi[-1] -= 1
            assert all(arb(fmpq(l, q)) <= a <= arb(fmpq(h, q)) or (l == 0 and iszero(p_)) or (h == q and iszero(p_ - 1)) for l, h, a, p_ in zip(lo, hi, ap, pt))
            C = [(l + h) // 2 for l, h in zip(lo, hi)]; R = [(h - l) // 2 for l, h in zip(lo, hi)]
            if any(cD) and not sum((arb(abs(z)) * fmpq(h - l, q) for z, l, h in zip(cD, lo, hi)), arb(0)) <= F.arb(lam): continue   # multiplier >= 0 on the box
            P = pre[cD]; X = [int(z) for z in P.shift(C, R, J).entries()]; err = (P.err * n * n) << (3 * J * (n - 1)); dv = [[0, 0] for _ in range(3)]; hs = [[[0, 0] for _ in range(3)] for _ in range(3)]
            for idx, z in enumerate(X):
                if z == 0: continue
                k = (idx // (n * n), idx // n % n, idx % n)
                for i in range(3):
                    if k[i]:
                        if sum(k) == 1: dv[i][0] = z
                        else: dv[i][1] += k[i] * abs(z)
                    for l in range(i, 3):
                        mu = k[i] * (k[i] - 1) if i == l else k[i] * k[l]
                        if mu:
                            if sum(k) == 2: hs[i][l][0] = mu * z
                            else: hs[i][l][1] += mu * abs(z)
            if corner: ok = all(dv[i][0] + dv[i][1] + err < 0 for i in range(3)); W = []
            else:
                W = [i for i in range(3) if not (i in Z and dv[i][0] - dv[i][1] - err > 0)]      # coordinates not removed by monotonicity
                g_ = lambda i, l, t: hs[min(i, l)][max(i, l)][t]
                Hm = [[g_(i, l, 0) - (sum(g_(i, t, 1) + err for t in W) if i == l else 0) for l in W] for i in W]; ok = pd3(Hm)
            if ok: info.update(e=e, multiplier_slope=[str(z) for z in cD], lo=lo, hi=hi, J=J, convex_coords=W, seconds=round(time.time() - T0, 1)); return info
    raise AssertionError(f"no contact box for {info}")

# ---------- (5) branch and bound ----------
_G = {}
def _init(ent, n, boxes):
    for sg in (1, -1): P = IntPoly.__new__(IntPoly); P.n = n; P.init(ent[sg]); _G[sg] = P
    _G["boxes"] = boxes
def _bnb(task):
    sg, C0, j0, depth = task; st = [(tuple(C0), j0)]; cnt = dict(out=0, contact=0, plain=0, mult=0, split=0, maxdepth=0); fail = []
    bx = [b for b in _G["boxes"] if b["sector"] == sg]
    while st:
        C, j = st.pop(); cnt["maxdepth"] = max(cnt["maxdepth"], j)
        if C[0] - 1 >= C[1] + 1 or C[1] - 1 >= C[2] + 1: cnt["out"] += 1; continue          # no interior point with U<=V<=T (faces are shared)
        Dc = Dshift(sg, C, (1, 1, 1), j)
        if Dc[(0, 0, 0)] + sum(abs(v) for k, v in Dc.items() if k != (0, 0, 0)) < 0: cnt["out"] += 1; continue
        J = 26
        if j <= J and any(all(b["lo"][i] <= (C[i] - 1) << (J - j) and (C[i] + 1) << (J - j) <= b["hi"][i] for i in range(3)) for b in bx): cnt["contact"] += 1; continue
        r = box_bound(_G[sg], sg, C, (1, 1, 1), j)
        if r: cnt["plain" if r == 1 else "mult"] += 1; continue
        if j >= depth: fail.append([sg, C, j]); 
        else:
            cnt["split"] += 1; st += [(tuple(2 * C[i] + s[i] for i in range(3)), j + 1) for s in itertools.product((-1, 1), repeat=3)]
        if len(fail) > 3: break
    return task, cnt, fail

def main():
    import multiprocessing as mp
    t0 = time.time(); fn = sys.argv[1]; out = sys.argv[2] if len(sys.argv) > 2 else None; np_ = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    cert = json.load(open(fn)); m, p = cert["m"], cert["p"]
    F = NF(cert["modulus"], {3: (fmpq(79, 100), fmpq(80, 100)), 7: (fmpq(17, 10), fmpq(18, 10)), 6: (fmpq(24, 10), fmpq(25, 10))}[m])
    L = parse(cert["L"]); w = [parse(z) for z in cert["weights"]]; vals = []
    for c in cert["contacts"]:
        for z in c[:3]:
            v = parse(z)
            if all(not iszero(v - u) for u in vals): vals.append(v)
    assert all(iszero(v) or F.arb(v) > 0 for v in vals)
    sizes = check_configuration(cert, F, L, w, vals); print(f"(1) configuration {sizes}: weights positive, sum 1, energy = L exactly = {float(F.arb(L).mid()):.15f}  t{time.time()-t0:.0f}", flush=True)
    S, piv = build(cert, F); print(f"(2) all blocks positive semidefinite (min LDL pivots {['%.1e' % z for z in piv]})  t{time.time()-t0:.0f}", flush=True)
    n = 1 + max(max(int(i) for i in k) for sg in S for P in S[sg] for k in P.to_dict()); terms = len({k for P in S[1] for k in P.to_dict()}); print("    slack polynomial: degree per variable", n - 1, "monomials", terms)
    ents = {sg: IntPoly(S[sg], F, n).ent for sg in (1, -1)}; cs = [(c, F, S, n, c[3]) for c in cert["contacts"]]
    mpc = mp.get_context("spawn"); boxes = []
    with ProcessPoolExecutor(min(np_, len(cs)), mpc, _cinit, (fn,)) as pool:
        for r in as_completed([pool.submit(_cjob, i) for i in range(len(cs))]): boxes.append(r.result())
    print(f"(3,4) {len(boxes)} contacts: slack and gradient exactly zero, local boxes 2^-e with (contact, sector, e) = {sorted((b['e'], b['contact'], b['sector']) for b in boxes)}  t{time.time()-t0:.0f}", flush=True)
    j0 = 4; g = 1 << (j0 - 1); DEPTH = int(os.environ.get("DEPTH", "24")); tasks = [(sg, (2 * a + 1, 2 * b + 1, 2 * c + 1), j0, DEPTH) for sg in (1, -1) for a in range(g) for b in range(a, g) for c in range(b, g)]
    tot = {}; fails = []; tp = time.time()
    done = 0
    with ProcessPoolExecutor(np_, mpc, _init, (ents, n, boxes)) as pool:
        for i, fu in enumerate(as_completed([pool.submit(_bnb, t) for t in tasks])):
            tk, cnt, f = fu.result(); done += 1
            for k, v in cnt.items(): tot[k] = max(tot.get(k, 0), v) if k == "maxdepth" else tot.get(k, 0) + v
            fails += f
            if time.time() - tp > 15: tp = time.time(); print(f"    {i+1}/{len(tasks)} {tot} fails {len(fails)} t{tp-t0:.0f}", flush=True)
    ok = not fails and done == len(tasks) and len(boxes) == len(cs); print(f"(5) branch and bound: {tot} failures {len(fails)} {fails[:5]}  t{time.time()-t0:.0f}\nRESULT: {'VERIFIED' if ok else 'NOT VERIFIED'}", flush=True)
    if out: json.dump(dict(certificate=os.path.basename(fn), m=m, p=p, verified=ok, L=cert["L"], L_float=float(F.arb(L).mid()), field=cert["field"], K=cert["K"], degrees=cert["degrees"], min_pivots=piv, slack_degree=n - 1, slack_monomials=terms, contacts=boxes, bnb=tot, failures=fails, seconds=round(time.time() - t0, 1), cert_bytes=os.path.getsize(fn)), open(out, "w"), indent=1)
def _cinit(fn):
    cert = json.load(open(fn)); m = cert["m"]; F = NF(cert["modulus"], {3: (fmpq(79, 100), fmpq(80, 100)), 7: (fmpq(17, 10), fmpq(18, 10)), 6: (fmpq(24, 10), fmpq(25, 10))}[m]); S, _ = build(cert, F)
    n = 1 + max(max(int(i) for i in k) for sg in S for P in S[sg] for k in P.to_dict()); _G["c"] = (cert, F, S, n)
def _cjob(i): cert, F, S, n = _G["c"]; c = cert["contacts"][i]; return contact_box(c, F, S, n, c[3])
if __name__ == "__main__": main()
