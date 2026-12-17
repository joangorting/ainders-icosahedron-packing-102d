#!/usr/bin/env python3
"""Standalone, Stdlib-Only, ZERO-GLPK Pure-Integer Farkas Replay Verifier
for Tao Constant 102d (Regular Icosahedra in R^3) — Tier 1 RC3 (eta = 0.0003095, tgt = 1.541).

Pins SHA-256 hashes of verbatim Flyspeck inputs (commit 32948714cdf06d700af2c993c9a92b7b551d7af5):
  - flyspeck_inputs/string_archive.txt  (19,715 Isabelle-verified tame hypermaps)
  - flyspeck_inputs/head.mod            (header rules implemented explicitly below)
  - flyspeck_inputs/body.mod            (121 Flyspeck nonlinear-inequality LP templates, parsed as exact rationals)
and replays our serialized pure-integer Farkas certificate shards:
  - tier1_farkas_certs/shard_*.bin.xz

All certificate decisions use pure arbitrary-precision Python `int` and `fractions.Fraction`
with zero GLPK calls and zero IEEE floating-point operations (including integer nanosecond timing).
All structural and numerical checks raise explicit exceptions (zero `assert` statements), and
running under `-O` / `-OO` is refused at startup.
Verify the constant enclosures independently with `verify_constants_exact.py`.
"""

import sys
if sys.flags.optimize or not __debug__:
    raise RuntimeError("Refusing to run under Python -O / -OO.")

import ast
import glob
import hashlib
import gzip
import lzma
import os
import re
import struct
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

def check(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ValueError(msg)

EXPECTED_INPUT_SHA256 = {
    "body.mod": "a10909b4315a84c042bccb4cbd029f75fc2e7e299e5f28c577ade45c60353e63",
    "head.mod": "3301970f5cd6e5c70dcab2ac87b25430738f3d1339d315e6fdcd595c716d024e",
    "string_archive.txt": "5904a95d924ea7d8d03557c1706462da2f510e383820a41d80f5a7f5af32b121",
}

# ---------------------------------------------------------------------------
# Exact integer scaling & 60-digit-verified outward intervals at M = 10^12
# ---------------------------------------------------------------------------
M = 10**12       # fixed-point scale for LP matrix entries & bounds
S = 10**9        # fixed-point scale for dual multipliers y_int

# Exact rational target: T = 12 - 0.0003095 = 11.9996905 = 119996905 / 10000000
T_NUM = 119996905
T_DEN = 10000000

# >60-digit exact-rational verified (verify_constants_exact.py) outward integer intervals [lo, hi] enclosing BOTH
# the exact real constant AND Flyspeck head.mod decimal parameter at scale M = 10^12:
PI_IV              = (3141592653589, 3141592653590)
SOL0_IV            = ( 551285598432,  551285598433)
SQRT8_IV           = (2828427124746, 2828427124747)
RHO218_IV          = (1060742957877, 1060742957878)
SOL0_OVER_PI_IV    = ( 175479656091,  175479656092)
ONE_P_SOL0_PI_IV   = (1175479656091, 1175479656092)
PI_PLUS_SOL0_IV    = (3692878252022, 3692878252023)
TWO_PI_IV          = (6283185307179, 6283185307180)
FOUR_PI_IV         = (12566370614359, 12566370614360)
TGT_IV             = (1541000000000, 1541000000000)

# Exact rational bounds for 1/0.52 = 25/13 and 2.52/0.52 = 63/13 at scale M:
INV_052_IV         = (25 * M // 13, (25 * M + 12) // 13)
RHS_LN_IV          = (63 * M // 13, (63 * M + 12) // 13)

ZERO_IV = (0, 0)
ONE_IV  = (M, M)
MONE_IV = (-M, -M)

def frac_to_iv(fr: Fraction):
    """Exact outward integer interval [floor(fr*M), ceil(fr*M)]."""
    num = fr.numerator * M
    den = fr.denominator
    lo = num // den
    hi = -((-num) // den)
    return (lo, hi)

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])

def iv_neg(a):
    return (-a[1], -a[0])

def iv_mul_frac(a, fr: Fraction):
    """Multiply interval a (at scale M) by exact rational fr, outward rounded at scale M."""
    num, den = fr.numerator, fr.denominator
    p0 = a[0] * num
    p1 = a[1] * num
    lo_n = p0 if p0 <= p1 else p1
    hi_n = p1 if p0 <= p1 else p0
    return (lo_n // den, -((-hi_n) // den))

def iv_div_frac(a, fr: Fraction):
    return iv_mul_frac(a, Fraction(fr.denominator, fr.numerator))

def iv_scale_int(a, k: int):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)

# ---------------------------------------------------------------------------
# Exact AST parser for Flyspeck body.mod (121 inequalities, ZERO floats)
# ---------------------------------------------------------------------------
BODY_VAR_RE = re.compile(r"\b(azim2|azim3|azim|rhazim2|rhazim3|rhazim|sol|tau|y[1-6])\[(i,j|j)\]")
NUM_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d*|\.\d+|\d+)(?![A-Za-z0-9_])")

def _eval_linear_ast(node):
    """Evaluate an affine AST node into (dict{var_name: Fraction}, const_iv_at_M, exact_frac_or_None).
    All variable coefficients in body.mod are exact Fractions; constants may involve sqrt8.
    """
    if isinstance(node, ast.Expression):
        return _eval_linear_ast(node.body)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "F":
        s = node.args[0].value
        fr = Fraction(s)
        return ({}, frac_to_iv(fr), fr)
    if isinstance(node, ast.Name):
        if node.id == "sqrt8":
            return ({}, SQRT8_IV, None)
        if node.id.startswith("V__"):
            return ({node.id[3:]: Fraction(1)}, ZERO_IV, None)
        raise ValueError(f"Unexpected identifier in body.mod: {node.id}")
    if isinstance(node, ast.UnaryOp):
        vc, civ, fr = _eval_linear_ast(node.operand)
        if isinstance(node.op, ast.UAdd):
            return (vc, civ, fr)
        if isinstance(node.op, ast.USub):
            return ({k: -v for k, v in vc.items()}, iv_neg(civ), (-fr if fr is not None else None))
        raise ValueError(f"Unexpected unary op: {node.op}")
    if isinstance(node, ast.BinOp):
        v1, c1, f1 = _eval_linear_ast(node.left)
        v2, c2, f2 = _eval_linear_ast(node.right)
        if isinstance(node.op, ast.Add):
            out = dict(v1)
            for k, v in v2.items():
                out[k] = out.get(k, Fraction(0)) + v
                if out[k] == 0:
                    del out[k]
            return (out, iv_add(c1, c2), (f1 + f2 if (f1 is not None and f2 is not None) else None))
        if isinstance(node.op, ast.Sub):
            out = dict(v1)
            for k, v in v2.items():
                out[k] = out.get(k, Fraction(0)) - v
                if out[k] == 0:
                    del out[k]
            return (out, iv_sub(c1, c2), (f1 - f2 if (f1 is not None and f2 is not None) else None))
        if isinstance(node.op, ast.Mult):
            if f1 is not None:
                out = {k: v * f1 for k, v in v2.items() if v * f1 != 0}
                return (out, iv_mul_frac(c2, f1), (f1 * f2 if f2 is not None else None))
            if f2 is not None:
                out = {k: v * f2 for k, v in v1.items() if v * f2 != 0}
                return (out, iv_mul_frac(c1, f2), None)
            raise ValueError("Non-linear product in body.mod")
        if isinstance(node.op, ast.Div):
            if f2 is not None:
                out = {k: v / f2 for k, v in v1.items() if v != 0}
                return (out, iv_div_frac(c1, f2), (f1 / f2 if f1 is not None else None))
            raise ValueError("Division by non-constant in body.mod")
        raise ValueError(f"Unexpected binop: {node.op}")
    raise ValueError(f"Unexpected AST node: {ast.dump(node)}")

def parse_body_mod(body_path: str):
    """Parse Flyspeck body.mod into {name: (dom_set_name, [(var_base, is_face_var, a_lo, a_hi)], lb_lo, lb_hi)}."""
    txt = open(body_path, "r", encoding="ascii").read()
    clean = "\n".join(l for l in txt.splitlines() if not l.strip().startswith("#"))
    stmts = [s.strip() for s in clean.split(";") if s.strip()]
    out = {}
    for s in stmts:
        m = re.match(r"^(\w+)\s+'([^']*)'\s*\{\s*\(i,j\)\s+in\s+(\w+)\s*\}\s*:\s*(.*?)\s*>=\s*0\.0$", s, re.S)
        if not m:
            raise ValueError(f"Could not parse body.mod statement: {s[:120]}")
        name, _cid, dom_set, expr = m.groups()
        expr2 = BODY_VAR_RE.sub(lambda mm: f"V__{mm.group(1)}", expr)
        expr2 = NUM_RE.sub(lambda mm: f'F("{mm.group(1)}")', expr2)
        tree = ast.parse(expr2, mode="eval")
        vc, civ, _ = _eval_linear_ast(tree)
        # expr >= 0  <==>  sum a_k v_k >= -const
        lb_lo, lb_hi = iv_neg(civ)
        terms = []
        for vbase, fr in sorted(vc.items()):
            alo, ahi = frac_to_iv(fr)
            is_face = vbase in ("sol", "tau")
            terms.append((vbase, is_face, alo, ahi))
        check(name not in out, f'Duplicate body.mod row family {name}')
        out[name] = (dom_set, tuple(terms), lb_lo, lb_hi)
    return out

# ---------------------------------------------------------------------------
# Flyspeck archive loader, branching, and exact pure-int propagation
# ---------------------------------------------------------------------------
KEYS = (
    "std", "flat_free", "diag3", "sf", "ff", "af", "apex5", "apex4",
    "bt", "st", "e_225_252", "e_200_225", "218_252", "236_252", "218_236", "200_218",
)

def load_archive(path: str):
    out = []
    with open(path, "r", encoding="ascii") as fh:
        for l in fh:
            m = re.match(r'^"([\d_ ]+)"', l)
            if not m:
                continue
            a = [int(x) for x in m.group(1).replace("_", "").split()]
            n = a[1]
            i = 2
            F = []
            for _ in range(n):
                k = a[i]
                F.append(tuple(a[i + 1 : i + 1 + k]))
                i += k + 1
            check(i == len(a), f'Malformed archive line for id={a[0]}')
            out.append((str(a[0]), tuple(F)))
    return out

def rotL(i: int, x: tuple):
    i %= len(x)
    return x[i:] + x[:i]

def mk_root(h: str, F: tuple):
    fl = [v for f in F for v in f]
    c = lambda f: max(fl.count(v) for v in f)
    o = []
    for k in (6, 4, 5, 3):
        o += sorted([f for f in F if len(f) == k], key=lambda f: -c(f))
    b = {k: () for k in KEYS}
    b["std"] = tuple(o)
    b["id"] = h
    b["card_node"] = 1 + max(max(f) for f in F)
    return b

def std_faces(b):
    return b["std"] + b["flat_free"] + b["diag3"]

def all_faces(b):
    return std_faces(b) + b["sf"] + b["ff"] + b["af"] + b["apex5"] + b["apex4"]

def mod(b, **kw):
    n = dict(b)
    for a, v in kw.items():
        n[a] = tuple(v) + tuple(x for x in b[a] if x not in v)
    return n

def mod2(b, k, v):
    n = dict(b)
    if v not in b[k]:
        n[k] = (v,) + b[k]
    return n

def splitq(f, i):
    y = rotL(i, f)
    return (y[1], y[2], y[0]), rotL(-1, (y[0],) + y[2:])

def propagate_exact(b, T_num: int, T_den: int):
    """Exact pure-integer sound propagation (ZERO floats!).
    Sound under assumption sum_{i=0}^{N-1} ln[i] > T_num / T_den.
    Returns None iff sum ln[i] <= T_num / T_den is already proved by node excess alone.
    """
    fs = all_faces(b)
    dir_map = {}
    face_of_dart = {}
    for f in fs:
        L = len(f)
        for i in range(L):
            d = rotL(i, f)[:3]
            dir_map[(d[0], d[1])] = d
            face_of_dart[d] = f
    std3_set = {f for f in std_faces(b) if len(f) == 3}

    def add_opp(darts):
        out = set(darts)
        for d in list(out):
            opp = dir_map.get((d[1], d[0]))
            if opp is not None:
                out.add(opp)
        return out

    # 1. std3_small (y4+y5+y6 <= 6.25, y4,y5,y6 >= 2) => all 3 edges <= 2.25 (+ opposites by edge_sym)
    e_small_from_st = set()
    for f in b["st"]:
        for i in range(3):
            e_small_from_st.add(rotL(i, f))
    short_edges = add_opp(set(b["e_200_225"]) | e_small_from_st)
    long_edges = add_opp(set(b["e_225_252"]))

    # 2. long_edges (ye >= 2.25) => any incident std3 face has y4+y5+y6 >= 6.25 (std3_big)
    big_from_long = set(b["bt"])
    for d in long_edges:
        f = face_of_dart.get(d)
        if f in std3_set:
            big_from_long.add(f)

    n = dict(b)
    n["e_200_225"] = tuple(short_edges)
    n["e_225_252"] = tuple(long_edges)
    n["bt"] = tuple(big_from_long)

    # 3. Exact pure-integer node-excess budget:
    #    sum ln[i] > T_num/T_den  <==>  sum (yn[i] - 2) < (52/100) * (N - T_num/T_den)
    #    Multiply both sides by 100 * T_den:
    #      100 * T_den * sum (yn[i] - 2) < 52 * (N * T_den - T_num) = budget_scaled
    N = b["card_node"]
    budget_scaled = 52 * (N * T_den - T_num)
    n_236 = set(n["236_252"])
    n_218_236 = set(n["218_236"])
    n_218_252 = set(n["218_252"]) | n_236 | n_218_236
    highish = n_218_252 - n_236 - n_218_236
    min_excess_scaled = (36 * len(n_236) + 18 * len(n_218_252 - n_236)) * T_den
    if min_excess_scaled >= budget_scaled:
        return None  # Proved sum ln[i] <= T_num/T_den without an LP!
    rem_scaled = budget_scaled - min_excess_scaled
    if rem_scaled <= 18 * T_den:
        unclass = set(range(N)) - set(n["200_218"]) - n_218_252
        n["200_218"] = tuple(set(n["200_218"]) | unclass)
        n["218_236"] = tuple(n_218_236 | highish)
    n["218_252"] = tuple(n_218_252)
    return n

def apply_branch_split(b, kind: int, target):
    """Apply one of the 5 exhaustive Flyspeck case splits deterministically."""
    if kind == 0:  # face switch on b["std"][0]
        check(bool(b["std"]) and len(b["std"][0]) > 3, "Invalid face switch state")
        f = b["std"][0]
        c = dict(b)
        c["std"] = b["std"][1:]
        if len(f) == 4:
            o = []
            for i in (0, 1):
                p, q = splitq(f, i)
                o += [mod(c, ff=[p, q]), mod(c, sf=[p, q])]
            return o + [mod(c, diag3=[f])]
        if len(f) == 5:
            o = [mod(c, flat_free=[f])]
            for i in range(5):
                p, q = splitq(f, i)
                o.append(mod(c, ff=[p], apex4=[q]))
                y = rotL(i, f)
                o.append(mod(c, ff=[(y[1], y[2], y[0]), (y[3], y[4], y[2])], af=[(y[2], y[4], y[0])]))
            return o
        if len(f) == 6:
            o = [mod(c, flat_free=[f])]
            for i in range(6):
                p, q = splitq(f, i)
                o.append(mod(c, ff=[p], apex5=[q]))
            return o
        raise ValueError(f"Unsupported face size {len(f)}")
    elif kind == 1:  # std3 big/small split on triangle target = (v0, v1, v2)
        f = tuple(target)
        check(f in b["std"] and len(f) == 3, f"Invalid std3 split target {f}")
        return [mod(b, bt=[f]), mod(b, st=[f])]
    elif kind == 2:  # node 2.18 split on v
        v = target[0]
        check(len(target) == 1 and 0 <= v < b["card_node"], f"Invalid node 2.18 target {target}")
        return [mod2(b, "218_252", v), mod2(b, "200_218", v)]
    elif kind == 3:  # node 2.36 split on v in 218_252
        v = target[0]
        check(len(target) == 1 and v in b["218_252"], f"Invalid node 2.36 target {target}")
        return [mod2(b, "218_236", v), mod2(b, "236_252", v)]
    elif kind == 4:  # edge 2.25 split on dart triple d = (v0, v1, v2)
        d = tuple(target)
        check(len(d) == 3 and all(0 <= x < b["card_node"] for x in d), f"Invalid edge 2.25 target {d}")
        return [mod2(b, "e_225_252", d), mod2(b, "e_200_225", d)]
    else:
        raise ValueError(f"Unknown branch kind {kind}")

# ---------------------------------------------------------------------------
# Exact Flyspeck head.mod + body.mod LP builder (ZERO GLPK, ZERO FLOATS)
# ---------------------------------------------------------------------------
C_200   = (2 * M, 2 * M)
C_218   = (218 * M // 100, 218 * M // 100)
C_225   = (225 * M // 100, 225 * M // 100)
C_236   = (236 * M // 100, 236 * M // 100)
C_252   = (252 * M // 100, 252 * M // 100)
C_300   = (3 * M, 3 * M)
C_625   = (625 * M // 100, 625 * M // 100)
C_0206  = (206 * M // 1000, 206 * M // 1000)
C_04819 = (4819 * M // 10000, 4819 * M // 10000)
C_07120 = (7120 * M // 10000, 7120 * M // 10000)
C_0616  = (616 * M // 1000, 616 * M // 1000)
C_0477  = (477 * M // 1000, 477 * M // 1000)
C_8472  = (8472 * M // 1000, 8472 * M // 1000)
C_M275  = (-275 * M // 100, -275 * M // 100)
C_YAPEX_RHS = iv_sub((799 * M // 100, 799 * M // 100), iv_mul_frac(SQRT8_IV, Fraction(275, 100)))
C_M04   = (-4 * M // 10, -4 * M // 10)
C_049688 = (49688 * M // 100000, 49688 * M // 100000)
C_CROSS_RHS = iv_sub(frac_to_iv(Fraction(1903, 1000) - Fraction(8, 10) + Fraction(49688 * 8, 100000)), SQRT8_IV)

class LeafLP:
    """Exact Flyspeck LP representation for a branch state b (ZERO GLPK, ZERO FLOATS)."""

    def __init__(self, b, body_ineqs):
        self.b = b
        self.body_ineqs = body_ineqs
        N = b["card_node"]
        fs = all_faces(b)
        F_cnt = len(fs)
        self.N = N
        self.F_cnt = F_cnt

        idx = {}
        for j, f in enumerate(fs):
            for k in range(len(f)):
                idx[rotL(k, f)[:3]] = j

        e_dart = set()
        dart = set()
        face_deg = [len(f) for f in fs]
        face_darts = [[] for _ in range(F_cnt)]
        node_darts = [[] for _ in range(N)]
        for j, f in enumerate(fs):
            L = len(f)
            for k in range(L):
                i1, i2, i3 = f[k], f[(k + 1) % L], f[(k + 2) % L]
                e_dart.add((i1, i2, i3, j))
                dart.add((i1, j))
                face_darts[j].append((i1, j))
                node_darts[i1].append((i1, j))

        self.e_dart = e_dart
        self.dart = dart
        self.face_deg = face_deg
        self.face_darts = face_darts
        self.node_darts = node_darts

        s_faces = std_faces(b)
        std3 = {j for j, f in enumerate(s_faces) if len(f) == 3}
        std4 = {j for j, f in enumerate(s_faces) if len(f) == 4}
        std5 = {j for j, f in enumerate(s_faces) if len(f) == 5}
        std6 = {j for j, f in enumerate(s_faces) if len(f) == 6}
        std = std3 | std4 | std5 | std6
        std56_flat_free = {idx[x[:3]] for x in b["flat_free"]}
        std4_diag3 = {idx[x[:3]] for x in b["diag3"]}
        std3_big = {idx[x[:3]] for x in b["bt"]}
        std3_small = {idx[x[:3]] for x in b["st"]}

        dart_std3 = {(i, j) for (i, j) in dart if j in std3}
        dart_std3_big = {(i, j) for (i, j) in dart if j in std3_big}
        dart_std3_small = {(i, j) for (i, j) in dart if j in std3_small}
        dart_std4 = {(i, j) for (i, j) in dart if j in std4}
        dart3 = {(i, j) for (i, j) in dart if face_deg[j] == 3}

        apex_flat = {(x[0], idx[x[:3]]) for x in b["ff"]}
        apex_sup_flat = {(x[0], idx[x[:3]]) for x in b["sf"]}
        apex_A = {(x[0], idx[x[:3]]) for x in b["af"]}
        apex4 = {(x[0], idx[x[:3]]) for x in b["apex4"]}
        apex5 = {(x[0], idx[x[:3]]) for x in b["apex5"]}
        d_edge_225_252 = {(x[0], idx[x[:3]]) for x in b["e_225_252"]}
        d_edge_200_225 = {(x[0], idx[x[:3]]) for x in b["e_200_225"]}

        node_218_252 = set(b["218_252"])
        node_236_252 = set(b["236_252"])
        node_218_236 = set(b["218_236"])
        node_200_218 = set(b["200_218"])

        by_pair = {}
        for (i1, i2, i3, j) in e_dart:
            by_pair.setdefault((i2, i3), []).append((i1, j))
        edge = set()
        for (i1, i2, i3, j1) in e_dart:
            for (_i0, j2) in by_pair.get((i3, i2), ()):
                edge.add((i2, j1, i3, j2))

        asf_by_pair = {}
        for (i1, i2, i3, j) in e_dart:
            if (i1, j) in apex_sup_flat:
                asf_by_pair.setdefault((i2, i3), []).append((i1, j))
        apex_sup_flat_pair = set()
        for (i1, i2, i3, j1) in e_dart:
            if (i1, j1) in apex_sup_flat:
                for (i4, j2) in asf_by_pair.get((i3, i2), ()):
                    apex_sup_flat_pair.add((i1, j1, i4, j2))

        dartX = (
            set(apex5)
            | {(i1, j) for (i1, i2, i3, j) in e_dart if (i3, j) in apex5}
            | {(i2, j) for (i1, i2, i3, j) in e_dart if (i3, j) in apex5}
            | {(i, j) for (i, j) in dart if j in (std4 | std5 | std6)}
        )
        dartY = (
            set(apex_sup_flat)
            | set(apex4)
            | {(i1, j) for (i1, i2, i3, j) in e_dart if (i2, j) in apex4}
        )
        dart4_diag3 = {(i, j) for (i, j) in dart if j in std4_diag3}
        dart4_diag3_b = dart4_diag3

        dart_std3_200_218 = {
            (i2, j) for (i1, i2, i3, j) in e_dart
            if i1 in node_200_218 and i2 in node_200_218 and i3 in node_200_218 and j in std3
        }
        apex_std3_hll = {
            (i2, j) for (i1, i2, i3, j) in e_dart
            if i1 in node_200_218 and i2 in node_218_252 and i3 in node_200_218 and j in std3
        }
        apex_std3_lhh = {
            (i2, j) for (i1, i2, i3, j) in e_dart
            if i1 in node_218_252 and i2 in node_200_218 and i3 in node_218_252 and j in std3
        }
        dart_std3_small_200_218 = dart_std3_200_218 & dart_std3_small
        dart_std3_big_200_218 = dart_std3_200_218 & dart_std3_big
        apex_std3_small_hll = apex_std3_hll & dart_std3_small

        apex_flat_hll = {
            (i, j) for (i1, i, i3, j) in e_dart
            if i1 in node_200_218 and i in node_218_252 and i3 in node_200_218 and (i, j) in apex_flat
        }
        dart_mll_w = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_225_252 and (i, j) in apex_std3_hll and i in node_218_236
        }
        dart_mll_n = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_200_225 and (i, j) in apex_std3_hll and i in node_218_236
        }
        dart_Hll_n = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_200_225 and (i, j) in apex_std3_hll and i in node_236_252
        }
        dart_Hll_w = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_225_252 and (i, j) in apex_std3_hll and i in node_236_252
        }
        apexf4  = {(i2, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex4}
        apexff4 = {(i3, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex4}
        apexf5  = {(i2, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex5}
        apexff5 = {(i3, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex5}
        apexfA  = {(i2, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex_A}
        apexffA = {(i3, j) for (i1, i2, i3, j) in e_dart if (i1, j) in apex_A}
        dart_std3_lw = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_225_252 and (i, j) in dart_std3_big and i in node_200_218
        }
        dart_std3_mini = dart_std3_small_200_218 | {
            (i1, j) for (i1, i2, i3, j) in e_dart
            if (i1, j) in d_edge_200_225 and (i2, j) in d_edge_200_225 and (i3, j) in d_edge_200_225
            and i1 in node_200_218 and i2 in node_200_218 and i3 in node_200_218 and j in std3
        }
        apex_flat_l = {(i, j) for (i, j) in apex_flat if i in node_200_218}
        apex_flat_h = {(i, j) for (i, j) in apex_flat if i in node_218_252}
        apex_std3_lll_xww = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i, j) in d_edge_225_252 and (i3, j) in d_edge_225_252 and (i, j) in dart_std3_200_218
        }
        apex_std3_lll_wxx = {
            (i, j) for (i, i2, i3, j) in e_dart
            if (i2, j) in d_edge_225_252 and (i, j) in dart_std3_200_218
        }

        self.sets = {
            "std3": std3, "std4": std4, "std5": std5, "std6": std6, "std": std,
            "std56_flat_free": std56_flat_free, "std4_diag3": std4_diag3,
            "std3_big": std3_big, "std3_small": std3_small,
            "dart": dart, "dart3": dart3, "dart_std3": dart_std3,
            "dart_std3_big": dart_std3_big, "dart_std3_small": dart_std3_small,
            "dart_std4": dart_std4,
            "apex_flat": apex_flat, "apex_sup_flat": apex_sup_flat, "apex_A": apex_A,
            "apex4": apex4, "apex5": apex5,
            "d_edge_225_252": d_edge_225_252, "d_edge_200_225": d_edge_200_225,
            "node_218_252": node_218_252, "node_236_252": node_236_252,
            "node_218_236": node_218_236, "node_200_218": node_200_218,
            "edge": edge, "apex_sup_flat_pair": apex_sup_flat_pair,
            "dartX": dartX, "dartY": dartY,
            "dart4_diag3": dart4_diag3, "dart4_diag3_b": dart4_diag3_b,
            "dart_std3_200_218": dart_std3_200_218,
            "apex_std3_hll": apex_std3_hll, "apex_std3_lhh": apex_std3_lhh,
            "dart_std3_small_200_218": dart_std3_small_200_218,
            "dart_std3_big_200_218": dart_std3_big_200_218,
            "apex_std3_small_hll": apex_std3_small_hll,
            "apex_flat_hll": apex_flat_hll,
            "dart_mll_w": dart_mll_w, "dart_mll_n": dart_mll_n,
            "dart_Hll_n": dart_Hll_n, "dart_Hll_w": dart_Hll_w,
            "apexf4": apexf4, "apexff4": apexff4, "apexf5": apexf5, "apexff5": apexff5,
            "apexfA": apexfA, "apexffA": apexffA,
            "dart_std3_lw": dart_std3_lw, "dart_std3_mini": dart_std3_mini,
            "apex_flat_l": apex_flat_l, "apex_flat_h": apex_flat_h,
            "apex_std3_lll_xww": apex_std3_lll_xww, "apex_std3_lll_wxx": apex_std3_lll_wxx,
        }

        var_id = {}
        xl = []
        xu = []

        def add_var(key, lo_iv, hi_iv):
            cid = len(xl)
            var_id[key] = cid
            xl.append(lo_iv[0])
            xu.append(hi_iv[1])
            return cid

        for i in range(N):
            add_var(("ln", i), ZERO_IV, ONE_IV)
        for i in range(N):
            add_var(("yn", i), C_200, C_252)
        for i in range(N):
            add_var(("rho", i), ONE_IV, ONE_P_SOL0_PI_IV)
        for j in range(F_cnt):
            add_var(("sol", j), ZERO_IV, FOUR_PI_IV)
        for j in range(F_cnt):
            add_var(("tau", j), ZERO_IV, TGT_IV)
        for d in sorted(dart):
            add_var(("azim", d[0], d[1]), ZERO_IV, PI_IV)
            add_var(("rhazim", d[0], d[1]), ZERO_IV, PI_PLUS_SOL0_IV)
            add_var(("ye", d[0], d[1]), C_200, C_300)
            add_var(("y1", d[0], d[1]), C_200, C_252)
            add_var(("y2", d[0], d[1]), C_200, C_252)
            add_var(("y3", d[0], d[1]), C_200, C_252)
            add_var(("y5", d[0], d[1]), C_200, C_300)
            add_var(("y6", d[0], d[1]), C_200, C_300)
        for d in sorted(dart3):
            add_var(("azim2", d[0], d[1]), ZERO_IV, PI_IV)
            add_var(("azim3", d[0], d[1]), ZERO_IV, PI_IV)
            add_var(("rhazim2", d[0], d[1]), ZERO_IV, PI_PLUS_SOL0_IV)
            add_var(("rhazim3", d[0], d[1]), ZERO_IV, PI_PLUS_SOL0_IV)
            add_var(("y4", d[0], d[1]), C_200, C_300)
        for d in sorted(dart_std4):
            add_var(("y8", d[0], d[1]), C_200, C_252)
            add_var(("y9", d[0], d[1]), C_200, C_252)

        self.var_id = var_id
        self.xl = xl
        self.xu = xu
        self.num_cols = len(xl)

    def get_row(self, fam: str, key: tuple):
        """Return (rtype, bnd_lo, bnd_hi, terms) for a verified active row of this LP."""
        vid = self.var_id
        S_ = self.sets

        if fam in self.body_ineqs:
            dom_name, tmpl, lb_lo, lb_hi = self.body_ineqs[fam]
            if len(key) != 2 or key not in S_[dom_name]:
                raise ValueError(f"Invalid {fam}{key} not in {dom_name}")
            i, j = key
            terms = [
                (vid[(vb, j) if is_f else (vb, i, j)], alo, ahi)
                for (vb, is_f, alo, ahi) in tmpl
            ]
            return ("GE", lb_lo, lb_hi, terms)

        if fam == "azim_sum":
            (i,) = key
            if not (0 <= i < self.N): raise ValueError(key)
            terms = [(vid[("azim", d[0], d[1])], M, M) for d in self.node_darts[i]]
            return ("EQ", TWO_PI_IV[0], TWO_PI_IV[1], terms)

        if fam == "rhazim_sum":
            (i,) = key
            if not (0 <= i < self.N): raise ValueError(key)
            terms = [(vid[("rhazim", d[0], d[1])], M, M) for d in self.node_darts[i]]
            terms.append((vid[("rho", i)], -TWO_PI_IV[1], -TWO_PI_IV[0]))
            return ("EQ", 0, 0, terms)

        if fam == "sol_sum":
            (j,) = key
            if not (0 <= j < self.F_cnt): raise ValueError(key)
            k = self.face_deg[j]
            rhs = iv_scale_int(PI_IV, k - 2)
            terms = [(vid[("azim", d[0], d[1])], M, M) for d in self.face_darts[j]]
            terms.append((vid[("sol", j)], -M, -M))
            return ("EQ", rhs[0], rhs[1], terms)

        if fam == "tau_sum":
            (j,) = key
            if not (0 <= j < self.F_cnt): raise ValueError(key)
            k = self.face_deg[j]
            rhs = iv_scale_int(PI_PLUS_SOL0_IV, k - 2)
            terms = [(vid[("rhazim", d[0], d[1])], M, M) for d in self.face_darts[j]]
            terms.append((vid[("tau", j)], -M, -M))
            return ("EQ", rhs[0], rhs[1], terms)

        if fam == "ln_def":
            (i,) = key
            if not (0 <= i < self.N): raise ValueError(key)
            return ("EQ", RHS_LN_IV[0], RHS_LN_IV[1], [
                (vid[("ln", i)], M, M),
                (vid[("yn", i)], INV_052_IV[0], INV_052_IV[1]),
            ])

        if fam == "rho_def":
            (i,) = key
            if not (0 <= i < self.N): raise ValueError(key)
            return ("EQ", ONE_P_SOL0_PI_IV[0], ONE_P_SOL0_PI_IV[1], [
                (vid[("rho", i)], M, M),
                (vid[("ln", i)], SOL0_OVER_PI_IV[0], SOL0_OVER_PI_IV[1]),
            ])

        if fam == "edge_sym":
            if key not in S_["edge"]: raise ValueError(key)
            i1, j1, i2, j2 = key
            return ("EQ", 0, 0, [(vid[("ye", i1, j1)], M, M), (vid[("ye", i2, j2)], -M, -M)])

        if fam == "y1_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            return ("EQ", 0, 0, [(vid[("y1", i1, j)], M, M), (vid[("yn", i1)], -M, -M)])

        if fam == "y2_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            return ("EQ", 0, 0, [(vid[("y2", i1, j)], M, M), (vid[("yn", i2)], -M, -M)])

        if fam == "y3_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            return ("EQ", 0, 0, [(vid[("y3", i1, j)], M, M), (vid[("yn", i3)], -M, -M)])

        if fam == "y4_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            if (i1, j) not in S_["dart3"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("y4", i1, j)], M, M), (vid[("ye", i2, j)], -M, -M)])

        if fam == "y5_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            return ("EQ", 0, 0, [(vid[("y5", i1, j)], M, M), (vid[("ye", i3, j)], -M, -M)])

        if fam == "y6_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            return ("EQ", 0, 0, [(vid[("y6", i1, j)], M, M), (vid[("ye", i1, j)], -M, -M)])

        if fam == "y9_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            if (i1, j) not in S_["dart_std4"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("y9", i1, j)], M, M), (vid[("ye", i2, j)], -M, -M)])

        if fam == "y8_def":
            if key not in self.e_dart: raise ValueError(key)
            i3, i1, i2, j = key
            if (i1, j) not in S_["dart_std4"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("y8", i1, j)], M, M), (vid[("y5", i3, j)], -M, -M)])

        if fam == "azim2c":
            if key not in self.e_dart: raise ValueError(key)
            i1, i2, i3, j = key
            if (i2, j) not in S_["dart3"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("azim2", i2, j)], M, M), (vid[("azim", i3, j)], -M, -M)])

        if fam == "azim3c":
            if key not in self.e_dart: raise ValueError(key)
            i1, i2, i3, j = key
            if (i2, j) not in S_["dart3"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("azim3", i2, j)], M, M), (vid[("azim", i1, j)], -M, -M)])

        if fam == "rhazim2c":
            if key not in self.e_dart: raise ValueError(key)
            i1, i2, i3, j = key
            if (i2, j) not in S_["dart3"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("rhazim2", i2, j)], M, M), (vid[("rhazim", i3, j)], -M, -M)])

        if fam == "rhazim3c":
            if key not in self.e_dart: raise ValueError(key)
            i1, i2, i3, j = key
            if (i2, j) not in S_["dart3"]: raise ValueError(key)
            return ("EQ", 0, 0, [(vid[("rhazim3", i2, j)], M, M), (vid[("rhazim", i1, j)], -M, -M)])

        if fam == "RHA":
            if key not in self.dart: raise ValueError(key)
            i, j = key
            return ("GE", 0, 0, [(vid[("rhazim", i, j)], M, M), (vid[("azim", i, j)], -M, -M)])

        if fam == "RHB":
            if key not in self.dart: raise ValueError(key)
            i, j = key
            return ("LE", 0, 0, [
                (vid[("rhazim", i, j)], M, M),
                (vid[("azim", i, j)], -ONE_P_SOL0_PI_IV[1], -ONE_P_SOL0_PI_IV[0]),
            ])

        if fam == "RHBLO":
            if key not in self.dart or key[0] not in S_["node_200_218"]: raise ValueError(key)
            i, j = key
            return ("LE", 0, 0, [
                (vid[("rhazim", i, j)], M, M),
                (vid[("azim", i, j)], -RHO218_IV[1], -RHO218_IV[0]),
            ])

        if fam == "RHBHI":
            if key not in self.dart or key[0] not in S_["node_218_252"]: raise ValueError(key)
            i, j = key
            return ("GE", 0, 0, [
                (vid[("rhazim", i, j)], M, M),
                (vid[("azim", i, j)], -RHO218_IV[1], -RHO218_IV[0]),
            ])

        if fam == "yy1":
            if key not in S_["dart_std3_big"]: raise ValueError(key)
            i, j = key
            return ("GE", C_625[0], C_625[1], [
                (vid[("y4", i, j)], M, M), (vid[("y5", i, j)], M, M), (vid[("y6", i, j)], M, M)
            ])
        if fam == "yy2":
            if key not in S_["dart_std3_small"]: raise ValueError(key)
            i, j = key
            return ("LE", C_625[0], C_625[1], [
                (vid[("y4", i, j)], M, M), (vid[("y5", i, j)], M, M), (vid[("y6", i, j)], M, M)
            ])
        if fam == "yy3":
            (i,) = key
            if i not in S_["node_218_252"]: raise ValueError(key)
            return ("GE", C_218[0], C_218[1], [(vid[("yn", i)], M, M)])
        if fam == "yy4":
            (i,) = key
            if i not in S_["node_200_218"]: raise ValueError(key)
            return ("LE", C_218[0], C_218[1], [(vid[("yn", i)], M, M)])
        if fam == "yy5":
            (i,) = key
            if i not in S_["node_236_252"]: raise ValueError(key)
            return ("GE", C_236[0], C_236[1], [(vid[("yn", i)], M, M)])
        if fam == "yy6":
            (i,) = key
            if i not in S_["node_218_236"]: raise ValueError(key)
            return ("LE", C_236[0], C_236[1], [(vid[("yn", i)], M, M)])
        if fam == "yy7":
            (i,) = key
            if i not in S_["node_218_236"]: raise ValueError(key)
            return ("GE", C_218[0], C_218[1], [(vid[("yn", i)], M, M)])
        if fam == "yy8":
            if key not in S_["d_edge_225_252"]: raise ValueError(key)
            i, j = key
            return ("GE", C_225[0], C_225[1], [(vid[("ye", i, j)], M, M)])
        if fam == "yy9":
            if key not in S_["d_edge_200_225"]: raise ValueError(key)
            i, j = key
            return ("LE", C_225[0], C_225[1], [(vid[("ye", i, j)], M, M)])
        if fam == "yy10":
            if key not in self.dart or key[1] not in S_["std"]: raise ValueError(key)
            i, j = key
            return ("LE", C_252[0], C_252[1], [(vid[("ye", i, j)], M, M)])
        if fam == "yy11":
            if key not in S_["apex_flat"]: raise ValueError(key)
            i, j = key
            return ("GE", C_252[0], C_252[1], [(vid[("y4", i, j)], M, M)])
        if fam == "yy12":
            if key not in S_["apex_sup_flat"]: raise ValueError(key)
            i, j = key
            return ("GE", SQRT8_IV[0], SQRT8_IV[1], [(vid[("y4", i, j)], M, M)])
        if fam == "yy13":
            if key not in S_["apex_flat"] and key not in S_["apex_sup_flat"]: raise ValueError(key)
            i, j = key
            return ("LE", C_252[0], C_252[1], [(vid[("y5", i, j)], M, M)])
        if fam == "yy14":
            if key not in S_["apex_flat"] and key not in S_["apex_sup_flat"]: raise ValueError(key)
            i, j = key
            return ("LE", C_252[0], C_252[1], [(vid[("y6", i, j)], M, M)])
        if fam == "yy15":
            if key not in S_["dart3"] or key in S_["apex_sup_flat"]: raise ValueError(key)
            i, j = key
            return ("LE", SQRT8_IV[0], SQRT8_IV[1], [(vid[("y4", i, j)], M, M)])
        if fam == "yy16":
            if key not in S_["apex_A"]: raise ValueError(key)
            i, j = key
            return ("LE", C_252[0], C_252[1], [(vid[("y4", i, j)], M, M)])

        if fam == "tau3":
            (j,) = key
            if j not in S_["std3"]: raise ValueError(key)
            return ("GE", 0, 0, [(vid[("tau", j)], M, M)])
        if fam == "tau4":
            (j,) = key
            if j not in S_["std4"]: raise ValueError(key)
            return ("GE", C_0206[0], C_0206[1], [(vid[("tau", j)], M, M)])
        if fam == "tau5":
            (j,) = key
            if j not in S_["std5"]: raise ValueError(key)
            return ("GE", C_04819[0], C_04819[1], [(vid[("tau", j)], M, M)])
        if fam == "tau6":
            (j,) = key
            if j not in S_["std6"]: raise ValueError(key)
            return ("GE", C_07120[0], C_07120[1], [(vid[("tau", j)], M, M)])
        if fam == "tauB5h":
            if key not in S_["apex5"]: raise ValueError(key)
            i, j = key
            return ("GE", C_0616[0], C_0616[1], [(vid[("tau", j)], M, M)])
        if fam == "tauB4h":
            if key not in S_["apex4"]: raise ValueError(key)
            i, j = key
            return ("GE", C_0477[0], C_0477[1], [(vid[("tau", j)], M, M)])
        if fam == "tau5h":
            (j,) = key
            if j not in S_["std5"] or j not in S_["std56_flat_free"]: raise ValueError(key)
            return ("GE", C_0616[0], C_0616[1], [(vid[("tau", j)], M, M)])
        if fam == "perimZ":
            if key not in self.e_dart or key[3] not in S_["std4_diag3"]: raise ValueError(key)
            i1, i2, i3, j = key
            return ("GE", C_8472[0], C_8472[1], [
                (vid[("y5", i1, j)], M, M), (vid[("y6", i1, j)], M, M),
                (vid[("y5", i3, j)], M, M), (vid[("y6", i3, j)], M, M),
            ])
        if fam == "yapex_sup_flat":
            if key not in S_["apex_sup_flat_pair"]: raise ValueError(key)
            i1, j1, i2, j2 = key
            return ("GE", C_YAPEX_RHS[0], C_YAPEX_RHS[1], [
                (vid[("y5", i1, j1)], M, M), (vid[("y6", i1, j1)], M, M),
                (vid[("y5", i2, j2)], M, M), (vid[("y6", i2, j2)], M, M),
                (vid[("y4", i1, j1)], C_M275[0], C_M275[1]),
            ])
        if fam == "crossdiag":
            i1, i, i3, j1, k1, k2, k3, j2 = key
            if ((i1, i, i3, j1) not in self.e_dart or (k1, k2, k3, j2) not in self.e_dart
                or i != k3 or i3 != k2 or (i1, j1, k1, j2) not in S_["apex_sup_flat_pair"]):
                raise ValueError(key)
            return ("GE", C_CROSS_RHS[0], C_CROSS_RHS[1], [
                (vid[("azim", i, j1)], M, M),
                (vid[("azim", i, j2)], M, M),
                (vid[("y1", i, j1)], C_M04[0], C_M04[1]),
                (vid[("y2", i, j2)], C_049688[0], C_049688[1]),
                (vid[("y3", i, j1)], C_049688[0], C_049688[1]),
                (vid[("y5", i, j1)], C_049688[0], C_049688[1]),
                (vid[("y6", i, j2)], C_049688[0], C_049688[1]),
                (vid[("y4", i1, j1)], -M, -M),
            ])

        raise ValueError(f"Unknown constraint family: {fam}")

    def verify_leaf_int(self, is_ray: bool, duals, fam_table, T_num: int, T_den: int):
        """Pure arbitrary-precision integer weak-duality / Farkas ray verification (ZERO FLOATS!)."""
        n = self.num_cols
        d_lo = [0] * n
        d_hi = [0] * n
        if not is_ray:
            sm = S * M
            for j in range(self.N):
                d_lo[j] = sm
                d_hi[j] = sm

        U_hi = 0
        get_row = self.get_row
        for fam_id, key, yi in duals:
            if yi == 0:
                continue
            fam = fam_table[fam_id]
            rtype, bnd_lo, bnd_hi, terms = get_row(fam, key)
            if yi > 0:
                if rtype == "GE":
                    return False, 0
                U_hi += yi * bnd_hi
                for col, alo, ahi in terms:
                    d_lo[col] -= yi * ahi
                    d_hi[col] -= yi * alo
            else:
                if rtype == "LE":
                    return False, 0
                U_hi += yi * bnd_lo
                for col, alo, ahi in terms:
                    d_lo[col] -= yi * alo
                    d_hi[col] -= yi * ahi

        U_hi_M2 = U_hi * M
        xl = self.xl
        xu = self.xu
        for j in range(n):
            dl = d_lo[j]
            dh = d_hi[j]
            if dl == 0 and dh == 0:
                continue
            xlo = xl[j]
            xhi = xu[j]
            p1 = dl * xlo
            p2 = dl * xhi
            p3 = dh * xlo
            p4 = dh * xhi
            m = p1
            if p2 > m: m = p2
            if p3 > m: m = p3
            if p4 > m: m = p4
            U_hi_M2 += m

        if is_ray:
            return (U_hi_M2 < 0), U_hi_M2
        scale_total = S * M * M
        return (U_hi_M2 * T_den <= T_num * scale_total), U_hi_M2

# ---------------------------------------------------------------------------
# Compact binary certificate format (stdlib struct + gzip, ZERO external deps)
# ---------------------------------------------------------------------------
MAGIC = b"T102D01\n"

def decode_svarint(buf, pos):
    u = 0
    shift = 0
    while True:
        b = buf[pos]; pos += 1
        u |= (b & 0x7F) << shift
        if not (b & 0x80):
            break
        shift += 7
    v = (u >> 1) if not (u & 1) else -((u >> 1) + 1)
    return v, pos

def decode_tree(buf, pos, fam_arity):
    tag = buf[pos]; pos += 1
    if tag == 0:
        return (0,), pos
    if tag in (1, 2):
        nd = struct.unpack_from("<H", buf, pos)[0]; pos += 2
        duals = []
        for _ in range(nd):
            fid = buf[pos]; pos += 1
            ar = fam_arity[fid]
            key = tuple(buf[pos : pos + ar]); pos += ar
            yi, pos = decode_svarint(buf, pos)
            duals.append((fid, key, yi))
        return (tag, duals), pos
    if tag == 3:
        kind = buf[pos]; tlen = buf[pos + 1]; pos += 2
        target = tuple(buf[pos : pos + tlen]); pos += tlen
        nch = buf[pos]; pos += 1
        children = []
        for _ in range(nch):
            ch, pos = decode_tree(buf, pos, fam_arity)
            children.append(ch)
        return (3, kind, target, children), pos
    raise ValueError(f"Unknown tree tag {tag}")

def verify_tree(b, tree, body_ineqs, fam_table, T_num, T_den):
    tag = tree[0]
    if tag == 0:
        check(b is None, "Certificate claims PRUNED but exact propagation did not prune!")
        return 0, 0, 1, 0
    check(b is not None, "Non-pruned certificate node on already-pruned state")
    if tag in (1, 2):
        is_ray = (tag == 2)
        lp = LeafLP(b, body_ineqs)
        ok, u_m2 = lp.verify_leaf_int(is_ray, tree[1], fam_table, T_num, T_den)
        check(ok, f"Leaf verification FAILED for id={b['id']} is_ray={is_ray} u_m2={u_m2}")
        if is_ray:
            return 0, 1, 0, 0
        return 1, 0, 0, u_m2
    if tag == 3:
        _, kind, target, children = tree
        child_states = apply_branch_split(b, kind, target)
        check(
            len(child_states) == len(children),
            f"Branch arity mismatch for id={b['id']} kind={kind}: expected {len(child_states)}, got {len(children)}",
        )
        tf = ti = tp = 0
        max_u = 0
        for cs, ctree in zip(child_states, children):
            cs2 = propagate_exact(cs, T_num, T_den)
            f1, i1, p1, u1 = verify_tree(cs2, ctree, body_ineqs, fam_table, T_num, T_den)
            tf += f1; ti += i1; tp += p1
            if u1 > max_u: max_u = u1
        return tf, ti, tp, max_u
    raise ValueError(f"Unknown tag {tag}")

_WORKER_ARCHIVE = None
_WORKER_BODY = None

def _init_worker(archive_map, body_ineqs):
    global _WORKER_ARCHIVE, _WORKER_BODY
    _WORKER_ARCHIVE = archive_map
    _WORKER_BODY = body_ineqs

def _verify_shard(shard_path):
    opener = lzma.open if shard_path.endswith(".xz") else gzip.open
    with opener(shard_path, "rb") as fh:
        buf = fh.read()
    pos = 0
    check(buf[:len(MAGIC)] == MAGIC, f"Bad magic in {shard_path}")
    pos += len(MAGIC)
    nfam = struct.unpack_from("<H", buf, pos)[0]; pos += 2
    fam_table = []
    fam_arity = []
    for _ in range(nfam):
        flen = buf[pos]; pos += 1
        fname = buf[pos : pos + flen].decode("ascii"); pos += flen
        ar = buf[pos]; pos += 1
        fam_table.append(fname)
        fam_arity.append(ar)
    nh = struct.unpack_from("<I", buf, pos)[0]; pos += 4
    seen_details = []
    tot_f = tot_i = tot_p = 0
    max_u = 0
    for _ in range(nh):
        hid = str(struct.unpack_from("<Q", buf, pos)[0]); pos += 8
        tree, pos = decode_tree(buf, pos, fam_arity)
        check(hid in _WORKER_ARCHIVE, f"Unknown archive hypermap id={hid}")
        F = _WORKER_ARCHIVE[hid]
        b0 = propagate_exact(mk_root(hid, F), T_NUM, T_DEN)
        fl, il, pl, u_m2 = verify_tree(b0, tree, _WORKER_BODY, fam_table, T_NUM, T_DEN)
        seen_details.append((hid, fl, il, pl, u_m2))
        tot_f += fl; tot_i += il; tot_p += pl
        if u_m2 > max_u: max_u = u_m2
    check(pos == len(buf), f"Trailing bytes in {shard_path}: {pos} != {len(buf)}")
    return os.path.basename(shard_path), seen_details, tot_f, tot_i, tot_p, max_u

def verify_density_bound_exact():
    """Exact pure-integer verification of phi_cong(I) < 0.893429405 < 0.893439343."""
    vol_I_hi = Fraction(505405614359890400, 10**17)
    s42_lo   = Fraction(565685424949238019, 10**17)
    m2_8_lo  = Fraction( 20331605815607142, 10**17)
    eta      = Fraction(3095, 10**7)
    denom_lo = s42_lo + m2_8_lo * eta
    target   = Fraction(893429405, 10**9)
    tj2009   = Fraction(893439343, 10**9)
    check(vol_I_hi < target * denom_lo, "Density bound check FAILED!")
    check(target < tj2009, "Target must strictly beat Torquato-Jiao ceiling")
    phi_12 = (vol_I_hi * 10**12) / denom_lo
    phi_ceil_int = -((-phi_12.numerator) // phi_12.denominator)
    return phi_ceil_int

def _fmt_ceil_10(u_m2: int, scale_total: int) -> str:
    u_ceil_10 = -((-(u_m2 * 10**10)) // scale_total)
    ip, fp = divmod(u_ceil_10, 10**10)
    return f"{ip}.{fp:010d}"

def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    check(workers >= 1, "Worker count must be positive")
    for fname, expected_sha in EXPECTED_INPUT_SHA256.items():
        fpath = os.path.join(base_dir, "flyspeck_inputs", fname)
        with open(fpath, "rb") as fh:
            got_sha = hashlib.sha256(fh.read()).hexdigest()
        check(got_sha == expected_sha, f"Flyspeck input SHA-256 mismatch for {fname}: {got_sha} != {expected_sha}")

    archive_path = os.path.join(base_dir, "flyspeck_inputs", "string_archive.txt")
    body_path = os.path.join(base_dir, "flyspeck_inputs", "body.mod")
    cert_dir = os.path.join(base_dir, "tier1_farkas_certs")
    shards = sorted(glob.glob(os.path.join(cert_dir, "shard_*.bin.xz")))
    check(len(shards) == 10, f"Expected 10 .bin.xz certificate shards in {cert_dir}, found {len(shards)}")

    t0_ns = time.monotonic_ns()
    archive = load_archive(archive_path)
    archive_map = {h: F for h, F in archive}
    check(len(archive) == len(archive_map) == 19715, f"Expected 19715 unique archive hypermaps, got {len(archive)}/{len(archive_map)}")
    body_ineqs = parse_body_mod(body_path)
    check(len(body_ineqs) == 121, f"Expected 121 body.mod inequalities, got {len(body_ineqs)}")

    print(f"Pinned Flyspeck inputs verified (SHA-256): {len(archive_map)} hypermaps, {len(body_ineqs)} body.mod families.")
    print(f"Replaying {len(shards)} certificate shards with workers={workers} (ZERO GLPK, pure-int certificate arithmetic)...")

    all_seen = set()
    details = []
    tot_f = tot_i = tot_p = 0
    max_u_m2 = 0
    if workers <= 1:
        _init_worker(archive_map, body_ineqs)
        results = [_verify_shard(sp) for sp in shards]
    else:
        with Pool(workers, initializer=_init_worker, initargs=(archive_map, body_ineqs)) as pool:
            results = pool.map(_verify_shard, shards)

    for sname, seen_details, fl, il, pl, u_m2 in results:
        details.extend(seen_details)
        for hid, _, _, _, _ in seen_details:
            check(hid not in all_seen, f"Duplicate hypermap {hid}!")
            all_seen.add(hid)
        tot_f += fl; tot_i += il; tot_p += pl
        if u_m2 > max_u_m2: max_u_m2 = u_m2

    check(all_seen == set(archive_map.keys()), f"Archive mismatch: certified {len(all_seen)} vs expected {len(archive_map)}")
    check((tot_f, tot_i, tot_p) == (42965, 229, 0), f"Unexpected leaf totals: {(tot_f, tot_i, tot_p)}")
    check(sum(r[1] for r in details) == tot_f and sum(r[2] for r in details) == tot_i, "Detail sum mismatch")
    check(max(r[4] for r in details) == max_u_m2, "Max U mismatch")

    scale_total = S * M * M
    check(max_u_m2 * T_DEN <= T_NUM * scale_total, "Global certificate bound exceeds T!")

    top5 = sorted(details, key=lambda r: -(r[1] + r[2] + r[3]))[:5]
    top5_ids = {r[0] for r in top5}
    rem_max_u = max(r[4] for r in details if r[0] not in top5_ids)
    rem_f = sum(r[1] for r in details if r[0] not in top5_ids)
    rem_i = sum(r[2] for r in details if r[0] not in top5_ids)

    print("Top 5 archive hypermaps by leaf count:")
    for hid, fl, il, pl, u_m2 in top5:
        print(f"  id={hid:>12s}  bound={fl:5d}  ray={il:3d}  pruned={pl:2d}  max_U_ceil10={_fmt_ceil_10(u_m2, scale_total)}")
    print(f"Remaining 19,710 hypermaps: bound={rem_f}  ray={rem_i}  max_U_ceil10={_fmt_ceil_10(rem_max_u, scale_total)}")
    print(f"Exact global max numerator : {max_u_m2} / {scale_total}")
    print(f"Exact gap below T*S*M^2    : {T_NUM * (scale_total // T_DEN) - max_u_m2}")

    phi_ceil_12 = verify_density_bound_exact()
    dt_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print("=" * 74)
    print("ZERO-GLPK PURE-INTEGER TIER-1 RC3 REPLAY VERIFICATION: PASS!")
    print("=" * 74)
    print(f"Archive hypermaps verified : {len(all_seen)} / {len(archive_map)} (100.000%)")
    print(f"Objective-bound leaves     : {tot_f}")
    print(f"Infeasible Farkas leaves   : {tot_i}")
    print(f"Total LP leaves verified   : {tot_f + tot_i}  (plus {tot_p} exact-budget pruned nodes)")
    print(f"Upward-rounded max_cert_U  : {_fmt_ceil_10(max_u_m2, scale_total)} <= 11.9996905  (exact int check PASS)")
    print(f"Tier-1 slack eta_1         : 0.0003095  (Flyspeck squander target tgt = 1.541)")
    print(f"Arithmetic density bound   : phi_cong(I) <= 0.{phi_ceil_12:012d} < 0.893429405 < 0.893439343")
    print(f"Wall-clock replay time     : {dt_ms} ms  (workers={workers})")

if __name__ == "__main__":
    main()
