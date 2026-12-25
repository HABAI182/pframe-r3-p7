"""Exact arithmetic in a real number field Q(a), a given by its monic minimal polynomial and an isolating enclosure."""
from flint import fmpq, fmpq_poly, fmpz, arb, ctx
import numpy as np

def _q(x): return x if isinstance(x, fmpq) else fmpq(int(x))

class Field:
    def __init__(s, modulus, root_fn, name):
        s.mod = fmpq_poly(modulus); s.deg = s.mod.degree(); s.root_fn = root_fn; s.name = name
    def __call__(s, *c): return El(s, fmpq_poly([_q(x) for x in c]))
    def root(s): return s.root_fn()          # arb enclosure at the current precision
class El:
    __slots__ = ("F", "p")
    def __init__(s, F, p): s.F, s.p = F, p
    def _c(s, o): return o.p if isinstance(o, El) else fmpq_poly([_q(o)])
    def __add__(s, o): return El(s.F, s.p + s._c(o))
    __radd__ = __add__
    def __neg__(s): return El(s.F, -s.p)
    def __sub__(s, o): return El(s.F, s.p - s._c(o))
    def __rsub__(s, o): return El(s.F, s._c(o) - s.p)
    def __mul__(s, o):
        if isinstance(o, El): return El(s.F, (s.p * o.p) % s.F.mod)
        return El(s.F, s.p * _q(o))
    __rmul__ = __mul__
    def __pow__(s, n):
        r = El(s.F, fmpq_poly([1]))
        for _ in range(int(n)): r = r * s
        return r
    def inv(s):
        g, u, v = s.p.xgcd(s.F.mod); assert g.degree() == 0; return El(s.F, u / g[0] % s.F.mod)
    def __truediv__(s, o): return s * o.inv() if isinstance(o, El) else El(s.F, s.p / _q(o))
    def __rtruediv__(s, o): return s.inv() * o
    def is0(s): return s.p.degree() < 0
    def __eq__(s, o): return (s - o).is0()
    def arb(s):
        x = s.F.root(); r = arb(0)
        for i in range(s.p.degree(), -1, -1): r = r * x + arb(s.p[i])
        return r
    def __float__(s): return float(s.arb().mid()) if s.p.degree() >= 0 else 0.0
    def coeffs(s): return [s.p[i] for i in range(s.F.deg)]
    def __repr__(s): return f"<{s.p} ~ {float(s):.12g}>"

FA = Field([fmpq(1, 45), 0, fmpq(-2, 3), 0, 1], lambda: ((5 + 2 * arb(5).sqrt()) / 15).sqrt(), "Q(a), 45a^4-30a^2+1=0, a=sqrt((5+2sqrt5)/15)")
FB = Field([-3, 0, 1], lambda: arb(3).sqrt(), "Q(sqrt3)")
FC = Field([-6, 0, 1], lambda: arb(6).sqrt(), "Q(sqrt6)")
def gram_values(m):
    """Field and the list of all exact absolute inner products of the configuration."""
    if m == 3:
        F = FA; a = F(0, 1); s5 = F(fmpq(-5, 2), 0, fmpq(15, 2)); return F, [F(0), F(1), F(fmpq(1, 3)), s5 / 3, s5 / 5, a, s5 / 15 * a.inv()]
    if m == 7: F = FB; return F, [F(0), F(1), F(fmpq(1, 2)), F(fmpq(1, 3)), F(0, fmpq(1, 3))]
    if m == 6: F = FC; return F, [F(0), F(1), F(fmpq(1, 2)), F(fmpq(1, 4)), F(0, fmpq(1, 4))]
def recognise(x, vals):
    c = [v for v in vals if abs(float(v) - x) < 1e-9]; assert len(c) == 1, x; return c[0]
