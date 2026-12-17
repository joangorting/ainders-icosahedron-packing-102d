#!/usr/bin/env python3
"""Standalone, Stdlib-Only, ZERO-FLOAT Exact-Rational Constants, Bridge-Margins,
and Euclidean Icosahedron-Graph Verifier for Tao Constant 102d (Tier-1 RC3).

Verifies using ONLY Python standard library (`fractions.Fraction`, `math.isqrt`,
`ast`, `re`, `itertools`) with ZERO external packages, ZERO IEEE floats, and
ZERO `assert` statements (refuses `-O` / `-OO`):

  1. >60-digit exact rational enclosures (via Machin's formula, alternating
     Taylor series, and integer square roots at grid 10^-80) of:
       pi, sol0, tau0, m1, 8*m2, eta_free, tau0 + 2*sol0*eta_1 < 1.541,
       4*sqrt(2)/(42*8*m2) > 0.66245, vol(I), 4*sqrt(2),
       Torquato-Jiao exact benchmark vol(I)/(4*sqrt(2)) = 0.893439342909...,
       Tier-1 density bound vol(I)/(4*sqrt(2) + 8*m2*0.0003095) < 0.893429405,
       and exploratory Tier-2 quotient at eta = 0.00790 (in (0.893185733, 0.893185734)).
  2. All 10 fixed-point M = 10^12 integer intervals hardcoded in
     `replay_tier1_zero_glpk.py` enclose BOTH the exact real mathematical
     constants AND the decimal parameters in `flyspeck_inputs/head.mod`.
  3. All numerical inequalities and eta-ceilings in the fixed-N Flyspeck
     reduction (DLWCHEM, XULJEPR, CRTTXAT, KCBLRQC/BDJYFFB1 star bounds,
     total squander < 1.541, and N=13 radius budget < 0.54).
  4. Exact Z[(1+sqrt(5))/2] Euclidean construction of the unit-inradius
     regular icosahedron I (12 vertices, 20 equilateral triangular faces,
     30 edges, circumradius gamma, midradius r_mid, vol(I), adjacent normal
     dot product sqrt(5)/3) and explicit graph isomorphism between its
     face-adjacency graph and the 20-vertex graph in
     `lean_bundle/Tao102dTier1/DodecahedronAlpha.lean`.
"""

import sys
if sys.flags.optimize or not __debug__:
    raise RuntimeError("Refusing to run under Python -O / -OO.")

import ast
import re
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, isqrt
from pathlib import Path

def check(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ValueError(msg)

M = 10**12
BIG = 10**80

def qfloor(x: Q) -> int:
    return x.numerator // x.denominator

class Iv:
    """Outward-rounded exact rational interval on the 1/BIG grid."""
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = Q(qfloor(Q(lo) * BIG), BIG)
        self.hi = Q(-qfloor(-Q(hi) * BIG), BIG)
        check(self.lo <= self.hi, f"Empty interval [{self.lo}, {self.hi}]")

    def __add__(self, b):
        b = iv(b)
        return Iv(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-iv(b))

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = iv(b)
        p = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Iv(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = iv(b)
        check(b.lo > 0, "Division by non-positive interval")
        return self * Iv(1 / b.hi, 1 / b.lo)

    def show(self, k: int = 23) -> str:
        x = qfloor(self.lo * 10**k)
        check(qfloor(self.hi * 10**k) == x, f"Interval wider than 10^-{k}")
        return f"{x // 10**k}.{x % 10**k:0{k}d}..."

def iv(x) -> Iv:
    return x if isinstance(x, Iv) else Iv(x)

def iv_sqrt(x) -> Iv:
    x = iv(x)
    check(x.lo >= 0, "Square root of negative interval")
    return Iv(Q(isqrt(qfloor(x.lo * BIG * BIG)), BIG),
              Q(1 + isqrt(qfloor(x.hi * BIG * BIG)), BIG))

def iv_atan(x) -> Iv:
    x = iv(x)
    check(0 < x.lo <= x.hi < 1, "atan argument out of (0, 1)")
    t, y = Iv(0), x
    for j in range(60):
        t += ((-1) ** j) * y / (2 * j + 1)
        y *= x * x
    return Iv(t.lo, (t + y / 121).hi)

def q_cos_pair(x: Q):
    check(0 < x < Q(3, 2), "cos argument out of (0, 3/2)")
    lo = sum(((-1) ** i) * x ** (2 * i) / factorial(2 * i) for i in range(18))
    return lo, lo + x ** 36 / factorial(36)

def fmt_trunc(x: Q, k: int = 12) -> str:
    a, b = divmod((x.numerator * 10**k) // x.denominator, 10**k)
    return f"{a}.{b:0{k}d}"

def verify_constants_and_replayer(root: Path):
    # 1. Exact >60-digit transcendental and algebraic constants
    pi = 16 * iv_atan(Q(1, 5)) - 4 * iv_atan(Q(1, 239))
    sol = pi / 2 - 6 * iv_atan(3 - iv_sqrt(8))
    tau = 4 * pi - 20 * sol
    m1 = sol * iv_sqrt(8) / tau
    slope = 8 * (6 * sol - pi) * iv_sqrt(2) / (6 * tau)  # 8 * m2
    den = iv_sqrt(32)                                     # 4 * sqrt(2)
    volume = iv_sqrt(28200 - 12600 * iv_sqrt(5))          # vol(I)
    eta = Q(3095, 10**7)
    bound = volume / (den + slope * eta)
    base = volume / den
    eta2 = Q(79, 10000)
    bound2 = volume / (den + slope * eta2)
    eta_free = (Iv("1.541") - tau) / (2 * sol)
    t1 = tau + 2 * eta * sol

    print("=== 1. Exact Rational Enclosures (>60-digit certified width) ===")
    for name, val in [
        ("pi", pi), ("sol0", sol), ("tau0", tau), ("m1", m1), ("8*m2", slope),
        ("eta_free", eta_free), ("tau0 + 2*sol0*eta_1", t1),
        ("4*sqrt(2)/(42*8*m2)", den / (42 * slope)),
        ("vol(I)", volume), ("4*sqrt(2)", den),
        ("Torquato-Jiao exact", base), ("Tier-1 bound", bound),
        ("Improvement", base - bound), ("Tier-2 exploratory (eta=0.00790)", bound2),
    ]:
        check(val.hi - val.lo < Q(1, 10**60), f"Precision check failed for {name}")
        print(f"  {name:34s}: {val.show()}")

    check((8 * m1 - 12 * slope - den).lo <= 0 <= (8 * m1 - 12 * slope - den).hi, "8*m1 - 96*m2 != 4*sqrt(2)")
    check(slope.lo > Q("0.20331605815607142") and slope.hi < Q("0.20331605815607143"), "8*m2 enclosure mismatch")
    check(tau.hi < Q("1.540658646") and sol.hi < Q("0.551285599"), "tau0/sol0 upper bounds failed")
    check(eta_free.lo > eta and t1.hi < Q("1.541"), "Tier-1 free slack failed")
    check(den.lo > 42 * slope.hi * Q("0.66245"), "Saturation threshold 0.66245 failed")
    check(Q("5.05405614359890399") < volume.lo <= volume.hi < Q("5.05405614359890400"), "vol(I) bounds failed")
    check(Q("5.65685424949238019") < den.lo <= den.hi < Q("5.65685424949238020"), "4*sqrt(2) bounds failed")
    check(bound.hi < Q("0.893429405") < Q("0.8934393429") < base.lo, "Headline density inequality failed")
    check((base - bound).lo > Q("0.0000099379"), "Gain check failed")
    check(Q("0.893185733") < bound2.lo <= bound2.hi < Q("0.893185734"), "Exploratory Tier-2 rounding check failed")

    # 2. Check all 10 hardcoded M=10^12 intervals in replay_tier1_zero_glpk.py
    print("=== 2. Replayer M=10^12 Intervals vs Exact Constants & head.mod ===")
    hdr = (root / "flyspeck_inputs" / "head.mod").read_text(encoding="utf-8")
    params = {k: Q(v) for k, v in re.findall(r"(?m)^param\s+(\w+)\s*:=\s*([0-9.]+)\s*;", hdr)}
    mod = ast.parse((root / "replay_tier1_zero_glpk.py").read_text(encoding="utf-8"))
    settings = {
        st.targets[0].id: st.value
        for st in mod.body
        if isinstance(st, ast.Assign) and isinstance(st.targets[0], ast.Name)
    }
    check(ast.unparse(settings["M"]) == "10 ** 12", "Replayer M != 10**12")
    check(ast.literal_eval(settings["T_NUM"]) == 119996905 and ast.literal_eval(settings["T_DEN"]) == 10**7, "Replayer T mismatch")

    def derived(a, b, c, d, e):
        return dict(
            PI_IV=a, SOL0_IV=b, SQRT8_IV=c, RHO218_IV=d, TGT_IV=e,
            SOL0_OVER_PI_IV=b / a, ONE_P_SOL0_PI_IV=1 + b / a,
            PI_PLUS_SOL0_IV=a + b, TWO_PI_IV=2 * a, FOUR_PI_IV=4 * a,
        )

    exact_map = derived(pi, sol, iv_sqrt(8), 1 + Q(9, 26) * sol / pi, Iv("1.541"))
    head_map = derived(*(iv(params[k]) for k in ("pi", "sol0", "sqrt8", "rho218", "tgt")))
    for key, x_exact in exact_map.items():
        lo_i, hi_i = ast.literal_eval(settings[key])
        for y in (x_exact, head_map[key]):
            check(Q(lo_i, M) <= y.lo <= y.hi <= Q(hi_i, M), f"Interval {key} fails enclosure")
        print(f"  {key:20s}: [{lo_i}, {hi_i}] / 10^12  OK")

    # 3. Fixed-N Flyspeck bridge margins & eta ceilings
    print("=== 3. Fixed-N Flyspeck Bridge Margins & Derived eta Ceilings ===")
    score = 12 - eta
    target = Q("1.541")
    check(target - t1.hi > Q("0.000000108506"), "Squander margin below 1.541 failed")

    def poly(n: int, sc: Q, isolated: bool) -> Q:
        return Q("0.591") * n - Q("0.0331") * (6 * n - 12) + Q("0.506") * sc + int(isolated)

    check(Q("0.591") - Q("0.0331") * 6 == Q("0.3924") > 0, "poly slope check failed")
    dlw_val = poly(16, score, False)
    xul_val = poly(13, score, True)
    check(dlw_val == Q("12.747443393") and dlw_val > 4 * Q("3.1416") > 4 * pi.hi, "DLWCHEM bound failed")
    check(xul_val == Q("12.570243393") and xul_val > 4 * Q("3.1416") > 4 * pi.hi, "XULJEPR bound failed")

    check(q_cos_pair(Q("0.816"))[0] > 1 - 2 / Q("2.52") ** 2, "arclength(2.52,2.52,2) > 0.816 failed")
    cr_lhs = 7 * (Q("0.816") + Q("0.146"))
    cr_rhs = 2 * Q("3.1416") + Q("0.146") * (3 + eta)
    check(cr_lhs == Q("6.734") and cr_rhs == Q("6.721245187") and cr_lhs > cr_rhs, "CRTTXAT bound failed")
    check(Q("0.52") * (1 + eta) == Q("0.52016094") < Q("0.54"), "N=13 radius excess bound failed")

    # KCBLRQC / BDJYFFB1 star bounds (matching KCBLRQC.vhl lp_data verbatim)
    check(2 * pi.hi < Q("6.28319") and pi.hi < Q("3.141593"), "KCBLRQC pi bounds failed")
    def star_lb(p: int, q: int, r: int) -> Q:
        a = Q("6.28319")
        x = Q("0.77") * p + Q("1.433") * q + Q("0.4819") * r
        if q == 0:
            return x - Q("0.626") * (a - Q("1.15") * r)
        if (p, q, r) == (4, 1, 1):
            check(Q("0.827") * Q("0.7573") - Q("0.626") == Q("0.0002871"), "(4,1,1) coeff check")
            return x + Q("0.173") * (Q("0.206") - Q("1.433")) - Q("0.626") * (a - Q("1.15")) - Q("0.0002871") * Q("3.141593")
        return x - Q("0.7573") * (a - Q("1.15") * r) + p * Q("0.852") * (Q("0.7573") - Q("0.626"))

    excluded_types = [
        (3, 0, 3), (3, 1, 2), (3, 2, 1), (4, 0, 2), (4, 1, 1), (6, 0, 1),
        (0, 5, 0), (1, 4, 0), (3, 3, 0), (4, 2, 0), (6, 1, 0),
    ]
    star_vals = {tp: star_lb(*tp) for tp in excluded_types}
    check(min(star_vals.values()) == star_vals[(4, 0, 2)] == Q("1.55032306") > target, "KCBLRQC min star failed")

    eta_dlw_31416 = (poly(16, Q(12), False) - 4 * Q("3.1416")) / Q("0.506")
    eta_xul_31416 = (poly(13, Q(12), True) - 4 * Q("3.1416")) / Q("0.506")
    eta_xul_exact = (poly(13, Q(12), True) - 4 * pi.hi) / Q("0.506")
    eta_crt_31416 = (Q("6.734") - 2 * Q("3.1416") - 3 * Q("0.146")) / Q("0.146")
    eta_kcb_printed = (star_vals[(4, 0, 2)] - tau.hi) / (2 * sol.hi)
    eta_kcb_2pi = (star_vals[(4, 0, 2)] + Q("0.626") * (Q("6.28319") - 2 * pi.hi) - tau.hi) / (2 * sol.hi)

    print(f"  DLWCHEM (n>=16) lower bound        : {fmt_trunc(dlw_val, 9)} > 12.5664  (ceiling eta > {fmt_trunc(eta_dlw_31416, 9)})")
    print(f"  XULJEPR (isolated) lower bound     : {fmt_trunc(xul_val, 9)} > 12.5664  (ceiling eta > {fmt_trunc(eta_xul_31416, 9)} [3.1416] / {fmt_trunc(eta_xul_exact, 9)} [exact 4pi])")
    print(f"  CRTTXAT (k>=7) contradiction       : 6.734 > {fmt_trunc(cr_rhs, 9)}     (ceiling eta > {fmt_trunc(eta_crt_31416, 9)})")
    print(f"  KCBLRQC tightest star (4,0,2)      : {fmt_trunc(star_vals[(4,0,2)], 8)} > 1.541 (standalone ceiling eta > {fmt_trunc(eta_kcb_printed, 9)} [6.28319] / {fmt_trunc(eta_kcb_2pi, 9)} [exact 2pi])")
    print(f"  Archive tgt=1.541 ceiling eta_free : {fmt_trunc(eta_free.lo, 12)} > 0.0003095 = eta_1")

def verify_icosahedron_graph_isomorphism(root: Path):
    print("=== 4. Exact Z[(1+sqrt(5))/2] Icosahedron Geometry & Lean Graph Isomorphism ===")
    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    def mul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
    def sq(x): return mul(x, x)
    def scale(a, x): return (a * x[0], a * x[1])
    def positive(x):
        a, b = x
        m = 2 * a + b
        if b < 0: return m > 0 and m * m > 5 * b * b
        if b == 0: return m > 0
        return m >= 0 or 5 * b * b > m * m
    def dot(x, y):
        s = (0, 0)
        for u, v in zip(x, y): s = add(s, mul(u, v))
        return s
    def combine(x, y, t): return tuple(add(u, scale(t, v)) for u, v in zip(x, y))
    def cycle(a):
        for k in range(3): yield tuple(a[k:] + a[:k])

    sign = (-1, 1)
    F = [tuple((v, 0) for v in x) for x in product(sign, repeat=3)]
    P = []
    for i, j in product(sign, repeat=2):
        F.extend(cycle([(0, 0), (-i, i), (0, j)]))
        P.extend(cycle([(0, 0), (0, i), (j, 0)]))
    check(len(set(F)) == 20 and len(set(P)) == 12, "Face/vertex counts mismatch")
    check(all(dot(f, f) == (3, 0) for f in F), "Face normal length check failed")
    check(all(dot(p, p) == (2, 1) for p in P), "Vertex radius check failed")
    t2 = (1, 1)
    t4 = sq(t2)
    sqrt5 = (-1, 2)
    check(sq(sqrt5) == (5, 0) and positive(sqrt5), "sqrt(5) identity failed")
    check(mul(t4, add((15, 0), scale(-6, sqrt5))) == scale(3, (2, 1)), "gamma^2 identity failed")

    faces = []
    for f in F:
        idx = []
        for j, p in enumerate(P):
            gap = add(t2, scale(-1, dot(p, f)))
            if gap == (0, 0): idx.append(j)
            else: check(positive(gap), "Vertex outside supporting half-space")
        check(len(idx) == 3, "Face not triangular")
        faces.append(set(idx))
    check(len({frozenset(c) for c in faces}) == 20, "Faces not distinct")
    a_sq = add((42, 0), scale(-18, sqrt5))  # unit-inradius edge length squared: a = sqrt(3)*(3 - sqrt(5))
    r_mid_sq_2 = add((9, 0), scale(-3, sqrt5))  # 2 * r_mid^2 = 3*(3 - sqrt(5))
    check(positive(a_sq), "a^2 > 0 check failed")
    check(scale(2, r_mid_sq_2) == mul(t2, a_sq), "r_mid^2 = phi^2 * a^2 / 4 identity failed")
    check(scale(8, add((15, 0), scale(-6, sqrt5))) == mul(a_sq, add((5, 0), sqrt5)),
          "gamma^2 = a^2 * (5 + sqrt(5)) / 8 identity failed")
    for c in faces:
        for i, j in combinations(c, 2):
            u = combine(P[i], P[j], -1)
            m = combine(P[i], P[j], 1)
            check(dot(u, u) == (4, 0), "Unscaled edge length check failed")
            check(mul(t4, a_sq) == scale(3, dot(u, u)), "Normalized edge length a^2 = 42 - 18*sqrt(5) check failed")
            check(scale(3, dot(m, m)) == scale(2, mul(t4, r_mid_sq_2)), "Midradius check failed")
    v = scale(10, add((7, 0), scale(-3, sqrt5)))
    check(mul(v, t4) == (20, 0), "vol(I) form 1 failed")
    check(scale(3, sq(v)) == add((28200, 0), scale(-12600, sqrt5)), "vol(I) form 2 failed")
    check(scale(3, v) == scale(5, a_sq), "vol(I) = (5*sqrt(3)/3)*a^2 identity failed")

    def adj(i, j): return len(faces[i] & faces[j]) == 2
    for i, j in combinations(range(20), 2):
        check((dot(F[i], F[j]) == sqrt5) == adj(i, j), "Adjacent normal dot product != sqrt(5)/3")
    check(sum(adj(i, j) for i, j in combinations(range(20), 2)) == 30, "Edge count != 30")

    lean = (root / "lean_bundle/Tao102dTier1/DodecahedronAlpha.lean").read_text(encoding="utf-8")
    pents = re.findall(r"⟨([\d, ]+)⟩", lean.split("def pentagons :")[1].split("/--")[0])
    pents = [list(map(int, p.split(","))) for p in pents]
    check(len(pents) == 12 and all(len(p) == 5 for p in pents), "Lean pentagon count failed")
    edges = {tuple(sorted((i, j))) for p in pents for i, j in zip(p, p[1:] + p[:1])}
    check(len(edges) == 30, "Lean edge count != 30")

    def extend(mapping):
        a = len(mapping)
        if a == 20: return mapping
        for b in range(20):
            if b not in mapping and all(adj(b, d) == ((c, a) in edges) for c, d in enumerate(mapping)):
                y = extend(mapping + [b])
                if y: return y
        return None

    perm = extend([])
    check(perm is not None, "No graph isomorphism to DodecahedronAlpha.lean found")
    check({frozenset(perm[a] for a in p) for p in pents} ==
          {frozenset(i for i, c in enumerate(faces) if j in c) for j in range(12)},
          "Pentagon/vertex incidence mismatch")
    print(f"  Explicit graph isomorphism (Lean 0..19 -> Euclidean faces): {perm}")
    print("  12 vertices, 20 triangular faces, 30 edges, a=sqrt(3)(3-sqrt(5)), r_mid, gamma, vol(I), sqrt(5)/3 dot products: PASS")

def main():
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
    verify_constants_and_replayer(root)
    verify_icosahedron_graph_isomorphism(root)
    print("=" * 74)
    print("EXACT-RATIONAL CONSTANTS, MARGINS, AND GEOMETRY CHECK: PASS!")
    print("=" * 74)

if __name__ == "__main__":
    main()
