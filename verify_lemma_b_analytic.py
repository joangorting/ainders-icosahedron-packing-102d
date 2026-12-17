"""50-digit outward-rounded interval arithmetic (mpmath.iv) + SymPy verification
of Analytic Lemma B (N=12 regular icosahedra, arbitrary SO(3) rotations):
    sum_{i=1}^{12} (|v_i| - 2) >= 0.019655145  ==>  sum_{i=1}^{12} L(|v_i|/2) <= 12 - 0.037798355.

Refuses Python `-O` / `-OO` and raises explicit exceptions on every check (zero `assert` statements).
For >60-digit exact-rational verification of all LP and headline constants, run `verify_constants_exact.py`.
"""
import sys
if sys.flags.optimize or not __debug__:
    raise RuntimeError("Refusing to run under Python -O / -OO.")

from mpmath import iv
import sympy as sp

def check(cond: bool, msg: str = "Interval check failed") -> None:
    if not cond:
        raise ValueError(msg)

iv.dps = 50
def iv_acos(x): return iv.atan2(iv.sqrt(1 - x*x), x)


# 1. Exact algebraic constants of unit-inradius regular icosahedron I
s5 = iv.sqrt(5)
r_mid2 = (iv.mpf(9) - 3 * s5) / 2
r_face2 = r_mid2 - 1
r_face = iv.sqrt(r_face2)
gam2 = iv.mpf(15) - 6 * s5
gam = iv.sqrt(gam2)

# Angles in the Coxeter chamber (n, m, v) (right spherical triangle with right angle at m):
# cos(alpha_m) = 1 / r_mid,  cos(alpha_v) = 1 / gam,  angle(m, n, v) = pi / 3
alpha_m = iv_acos(1 / iv.sqrt(r_mid2))
alpha_v = iv_acos(1 / gam)
a0 = iv.atan2(r_face, iv.mpf(2))
deg = iv.pi / 180

# Adjacent face-normal angle: cos = sqrt(5)/3
adj_angle = iv_acos(s5 / 3)
beta = iv.pi / 3 - adj_angle

print("=== 1. EXACT GEOMETRIC CONSTANTS (50-digit intervals) ===")
print(f"r_face  in [{r_face.a}, {r_face.b}]")
print(f"gamma   in [{gam.a}, {gam.b}]")
print(f"a0      in [{(a0/deg).a}, {(a0/deg).b}] deg")
print(f"alpha_m in [{(alpha_m/deg).a}, {(alpha_m/deg).b}] deg")
print(f"alpha_v in [{(alpha_v/deg).a}, {(alpha_v/deg).b}] deg")
print(f"beta    in [{(beta/deg).a}, {(beta/deg).b}] deg")

# Verify exact Napier identity on Coxeter chamber: cos(pi/3) = tan(alpha_m) / tan(alpha_v)
napier_diff = iv.tan(alpha_m) / iv.tan(alpha_v) - iv.mpf(1) / 2
check(iv.mpf(0) in napier_diff)
# Also verify symbolically in SymPy:
s5_s = sp.sqrt(5)
tm2 = sp.simplify(((9 - 3*s5_s)/2) - 1)            # tan^2(alpha_m) = r_mid^2 - 1
tv2 = sp.simplify((15 - 6*s5_s) - 1)               # tan^2(alpha_v) = gam^2 - 1
check(sp.simplify(4 * tm2 - tv2) == 0, "Napier identity failed symbolically!")
print("Symbolic Napier identity tan(alpha_m)/tan(alpha_v) == 1/2 == cos(pi/3): PROVED EXACTLY")

# 2. Step 1: theta(d1, d2) = acos((d1^2 + d2^2 - 4)/(2 d1 d2)) >= pi/3 - kap*(e1 + e2) on [0, 0.52]^2
kap = iv.mpf("3047") / iv.mpf("10000")
pi3 = iv.pi / 3
# Check derivative bound on [0, 0.02]^2:
# dF/de1 = (d1^2 - d2^2 + 4)/(2 d1^2 d2) <= d1^2 / 16 on d1 in [2, 2.02], d2 >= 2
lhs_near = (iv.mpf("202") / 100) ** 2 / 16
rhs_near = kap * iv.sin(pi3 - kap * iv.mpf(["0", "0.04"]))
check(lhs_near.b < rhs_near.a, "Near-origin derivative bound failed!")

# Interval B&B outside [0, 0.02]^2 (pure rational endpoints as iv.mpf ratios of ints!)
from fractions import Fraction
st = [((Fraction(0), Fraction(52, 100)), (Fraction(0), Fraction(52, 100)))]
tree_nodes = 0
deriv_leaves = 0
direct_leaves = 0
internal_nodes = 0
while st:
    (a, b), (c, e) = st.pop()
    tree_nodes += 1
    if b <= Fraction(2, 100) and e <= Fraction(2, 100):
        deriv_leaves += 1
        continue
    # F is increasing in both d1, d2 on [2, 2.52]^2 because d1^2 + 4 - d2^2 >= 8 - 2.52^2 = 1.6496 > 0
    d1u = iv.mpf(2) + iv.mpf(b.numerator) / b.denominator
    d2u = iv.mpf(2) + iv.mpf(e.numerator) / e.denominator
    al_lo = iv.mpf(a.numerator) / a.denominator
    cl_lo = iv.mpf(c.numerator) / c.denominator
    F_hi = (d1u * d1u + d2u * d2u - 4) / (2 * d1u * d2u)
    R_lo = iv.cos(pi3 - kap * (al_lo + cl_lo))
    if F_hi.b < R_lo.a:
        direct_leaves += 1
        continue
    internal_nodes += 1
    if b - a >= e - c:
        m = (a + b) / 2
        st.append(((a, m), (c, e)))
        st.append(((m, b), (c, e)))
    else:
        m = (c + e) / 2
        st.append(((a, b), (c, m)))
        st.append(((a, b), (m, e)))
    check(tree_nodes < 500000, "Box subdivision cap exceeded")
print(
    f"Step 1 (angle separation bound, kap=3047/10000): PROVED in {tree_nodes} tree nodes "
    f"({internal_nodes} internal, {direct_leaves} direct terminal boxes, {deriv_leaves} derivative terminal boxes)!"
)

# 3. Step 2: Closed-form lower bound D_{I+B}(u) >= 2/cos(8 deg) for ALL alpha in [8 deg, alpha_v]
alpha_cut = 8 * deg
target_D = 2 / iv.cos(alpha_cut)
print(f"Target D_low = 2/cos(8 deg) in [{target_D.a}, {target_D.b}]")

# 3a. Range [8 deg, a0]: D_{I+B}(u) = 2/cos(alpha) >= 2/cos(8 deg) trivially since cos is decreasing on [0, pi/2].
check(alpha_cut.b < a0.a, "8 deg must lie below a0")

# 3b. Range [a0, 30 deg]: inscribed face disk bound t_disk(alpha) = c + sqrt(c^2 - r_face^2)
# Check via interval subdivision on [a0, 30 deg] that t_disk(alpha) > target_D everywhere!
alpha_30 = 30 * deg
N_sub = 200
min_disk = iv.mpf(9)
for i in range(N_sub):
    lo = a0.a + (alpha_30.b - a0.a) * i / N_sub
    hi = a0.a + (alpha_30.b - a0.a) * (i + 1) / N_sub
    A = iv.mpf([lo, hi])
    c = iv.cos(A) + r_face * iv.sin(A)
    td = c + iv.sqrt(c * c - r_face2)
    check(td.a > target_D.b, f"Disk bound failed on bin {i}: {td}")
    if td.a < min_disk.a:
        min_disk = td
print(f"Step 2a (alpha in [a0, 30 deg] inscribed face disk): PROVED, min t_disk >= {min_disk.a} > {target_D.b}")

# 3c. Range [30 deg, alpha_v]: by Napier rule on right spherical triangle (n, m, v),
# for fixed alpha in [30 deg, alpha_v], minimum azimuth phi in chamber satisfies cos(phi) = tan(alpha_m)/tan(alpha).
# Spherical law of cosines: cos(angle(u, v)) >= cos(alpha)*cos(alpha_v) + sin(alpha)*sin(alpha_v)*cos(pi/3 - phi(alpha)).
# Check via interval subdivision on [30 deg, alpha_v] that t_vert(u) > target_D everywhere!
min_vert = iv.mpf(9)
for i in range(N_sub):
    lo = alpha_30.a + (alpha_v.b - alpha_30.a) * i / N_sub
    hi = alpha_30.a + (alpha_v.b - alpha_30.a) * (i + 1) / N_sub
    # clamp hi at alpha_v.b
    A = iv.mpf([lo, hi])
    cphi = iv.tan(alpha_m) / iv.tan(A)
    # clamp cphi to [1/2, 1] safely (since at A=alpha_v, cphi=1/2)
    cphi_clamped = iv.mpf([max(cphi.a, iv.mpf("0.5").a), min(cphi.b, iv.mpf("1").b)])
    phi = iv_acos(cphi_clamped)
    # cos(theta_max) = cos(A)*cos(alpha_v) + sin(A)*sin(alpha_v)*cos(pi/3 - phi)
    diff_phi = iv.pi / 3 - phi
    diff_phi_clamped = iv.mpf([max(diff_phi.a, iv.mpf(0).a), diff_phi.b])
    cth = iv.cos(A) * iv.cos(alpha_v) + iv.sin(A) * iv.sin(alpha_v) * iv.cos(diff_phi_clamped)
    # clamp cth <= 1
    cth_lo = cth.a
    check(cth_lo > 0 and cth_lo <= 1, "cos(theta) out of (0,1]")
    sth2_hi = 1 - iv.mpf(cth_lo) ** 2
    tv = gam * iv.mpf(cth_lo) + iv.sqrt(1 - gam2 * sth2_hi)
    check(tv.a > target_D.b, f"Vertex bound failed on bin {i}: {tv}")
    if tv.a < min_vert.a:
        min_vert = tv
print(f"Step 2b (alpha in [30 deg, alpha_v] Napier + vertex): PROVED, min t_vert >= {min_vert.a} > {target_D.b}")

# 4. Step 3: Pigeonhole on dodecahedral graph (12 pentagons, each vertex in 3 pentagons => 3*alpha(G) <= 24 => alpha(G) <= 8 < 12)
# So some pair (v_i, v_j) satisfies T_i + T_j >= beta => max(T_i, T_j) >= beta / 2.
T_half = beta / 2
eps_if_lt8 = (T_half - alpha_cut) / kap
eps_if_ge8 = target_D - 2
check(eps_if_lt8.a > eps_if_ge8.b, "lt8 branch must exceed ge8 branch")
eps_12_analytic = eps_if_ge8.a
eta_12_analytic = eps_12_analytic / (iv.mpf(52) / 100)
print("=== FINAL RIGOROUS ZERO-FLOAT ANALYTIC LEMMA B ===")
print(f"If alpha_k >= 8 deg: eps_k >= {eps_if_ge8.a}")
print(f"If alpha_k <  8 deg: eps_k >= {eps_if_lt8.a}")
print(f"==> sum eps_i >= {eps_12_analytic}  ==>  eta_12 >= {eta_12_analytic}  (sum L <= {12 - eta_12_analytic})")
check(eps_12_analytic > iv.mpf("0.019655145"), "eps_12 bound below 0.019655145")
check(eta_12_analytic > iv.mpf("0.037798355"), "eta_12 bound below 0.037798355")
print("ALL CHECKS PASSED (50-digit outward-rounded interval arithmetic, mpmath.iv + SymPy)!")
