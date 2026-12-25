# Tao Constant `102d` (Regular Icosahedra in $\mathbb{R}^3$) — Tier-1 `v1.0.0` Release & Verification Package

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Release:** `v1.0.0` (17 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25340470
- **GitHub Repository:** https://github.com/joangorting/ainders-icosahedron-packing-102d
- **Licensing:** Code, scripts, Farkas certificates, and Lean 4.34.1 formalizations under MIT (`LICENSE`; preserving Thomas C. Hales' MIT License on verbatim Flyspeck inputs in `flyspeck_inputs/LICENSE`); manuscript text and tables under CC BY 4.0.

To the best of our knowledge, this is the first improvement in 17 years on the Torquato–Jiao upper bound for the congruent packing density of regular icosahedra.

This archive provides the `v1.0.0` Tier-1 verification package for the upper bound on the congruent packing density of arbitrarily oriented congruent regular icosahedra in $\mathbb{R}^3$ under arbitrary translations and independent rotations in $\mathrm{SO}(3)$ (reserved entry `102d` in the `teorth/optimizationproblems` project):

$$\phi_{\mathrm{cong}}(I) \le \frac{\operatorname{vol}(I)}{4\sqrt{2} + 8m_2 \cdot 0.0003095} < 0.893429405 < 0.8934393429 < \frac{\operatorname{vol}(I)}{4\sqrt{2}}.$$

**Release provenance (`RC3 -> v1.0.0`):** Relative to the frozen, independently audited RC3 verification archive (`d599d92c7fb30156260d68dc9e9e66b52cf63aaf6a99a5251d5e634fc0d3bad2`), `v1.0.0` applies only a bounded identifier update inserting the Zenodo DOI, GitHub repository URL, and `v1.0.0` release metadata into `paper/main.tex` and `README.md`, with `paper/main.pdf` deterministically rebuilt and `SHA256SUMS.txt` regenerated. All 3 Python verifiers (`verify_constants_exact.py`, `verify_lemma_b_analytic.py`, `replay_tier1_zero_glpk.py`), all 6/6 Lean 4.34.1 files (`lean_bundle/`), all 10/10 compressed Farkas certificate shards (`tier1_farkas_certs/`), all 4/4 verbatim Flyspeck inputs (`flyspeck_inputs/`), `LICENSE`, and `paper/references.bib` remain 100% SHA-256 byte-identical to RC3.

## Contents

- `LICENSE`: Explicit MIT License for code, certificates, and Lean formalizations (preserving Thomas C. Hales' MIT License on verbatim Flyspeck inputs in `flyspeck_inputs/LICENSE`; manuscript text and tables under CC BY 4.0).
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf`: Manuscript compiled cleanly via Tectonic 0.17.0 with 0 diagnostics, 0 warnings, and cross-machine deterministic reproduction (`TZ=UTC SOURCE_DATE_EPOCH=1797508800`).
- `flyspeck_inputs/`: Verbatim MIT-licensed Flyspeck inputs pinned at commit `32948714cdf06d700af2c993c9a92b7b551d7af5` (`string_archive.txt` with 19,715 Isabelle-verified tame hypermaps, `head.mod`, `body.mod`, and `LICENSE`).
- `verify_constants_exact.py`: **Standalone, Python 3 stdlib-only, ZERO-FLOAT, ZERO-`assert`** verifier checking:
  1. `>60`-digit exact rational enclosures of $\pi, \operatorname{sol}_0, \tau_0, m_1, 8m_2, \eta_{\mathrm{free}}, \operatorname{vol}(I), 4\sqrt{2}$, Torquato–Jiao's exact formula, and the Tier-1 density bound;
  2. all 10 hardcoded $M = 10^{12}$ integer intervals in `replay_tier1_zero_glpk.py` against both exact real constants and `flyspeck_inputs/head.mod`;
  3. all fixed-$N$ Flyspeck bridge numerical bounds and derived $\eta$-ceilings (`DLWCHEM`, `XULJEPR`, `CRTTXAT`, `KCBLRQC`/`BDJYFFB1`, total squander $< 1.541$, $N = 13$ radius budget);
  4. exact $\mathbb{Z}[(1+\sqrt{5})/2]$ Euclidean construction of $I$ (including unit-inradius edge length $a = \sqrt{3}(3-\sqrt{5})$, $r_{\mathrm{mid}}$, $\gamma$, and $\operatorname{vol}(I)$) and explicit graph isomorphism from its 20 faces to `lean_bundle/Tao102dTier1/DodecahedronAlpha.lean`.
- `verify_lemma_b_analytic.py`: 50-digit outward-rounded interval arithmetic (`mpmath.iv`) + SymPy verification of Analytic Lemma B ($N = 12$: $\sum_{i=1}^{12} \varepsilon_i \ge 0.019655145$, $\eta_{12} \ge 0.037798355$), zero `assert` statements, refuses `-O`/`-OO`.
- `lean_bundle/`: Pure-`Init` Lean 4.34.1 integer-scaled arithmetic and combinatorial kernels (ZERO Mathlib dependency, ZERO `sorry`, ZERO `native_decide`, `-DwarningAsError=true`, `leanchecker --fresh` PASS on all 4 modules):
  - `Tao102dTier1/DodecahedronAlpha.lean`: $\alpha(G) = 8 < 12$ and 12-neighbor coincident-or-adjacent face pigeonhole.
  - `Tao102dTier1/SaturationLemma.lean`: Annulus cap $K \le 42$ (`352^3 - 100^3 = 42,614,208`), integer-scaled saturation accounting, and threshold checks up to $\eta = 0.66245$.
  - `Tao102dTier1/Tier1Arithmetic.lean`: Integer-scaled $N \le 11$ and $N = 12$ reductions, $\tau_0 + 2\operatorname{sol}_0 \cdot 0.0003095 < 1.541$, all 3 LP propagation rules, fixed-$N$ bridge arithmetic kernels (`DLWCHEM`, `XULJEPR`, `CRTTXAT`, $N = 13$ budget), pure-integer squaring enclosures for $\operatorname{vol}(I)$ and $4\sqrt{2}$, and final rational density inequalities.
- `replay_tier1_zero_glpk.py`: **Standalone, Python 3 stdlib-only, ZERO-GLPK, ZERO-FLOAT, ZERO-`assert`** pure-integer Farkas certificate replayer. Pins SHA-256 hashes of `head.mod`, `body.mod`, and `string_archive.txt`, refuses `-O`/`-OO`, implements `head.mod` rules explicitly, parses `body.mod` as exact rationals, and replays all 19,715 hypermaps / 43,194 terminal LP leaves (`42,965` objective-bound + `229` infeasible Farkas rays, `0` pruned; max certified bound `<= 11.9996904453 <= 11.9996905`).
- `tier1_farkas_certs/shard_00.bin.xz` .. `shard_09.bin.xz`: Compact canonical binary shards containing all 19,715 branch trees and exact integer dual vectors ($S_0 = 10^9$).
- `SHA256SUMS.txt`: Cryptographic SHA-256 manifest of all release files.

## One-Command Independent Verification (5 Gates)

1. **Verify cryptographic manifest:**
   ```bash
   shasum -a 256 -c SHA256SUMS.txt
   ```
2. **Verify >60-digit exact rational constants, bridge margins, and icosahedron graph isomorphism (stdlib Python 3 only):**
   ```bash
   python3 -I -S -B verify_constants_exact.py
   ```
3. **Replay all 19,715 hypermaps / 43,194 terminal Farkas leaves (ZERO GLPK, ZERO floats, stdlib Python 3 only):**
   ```bash
   python3 -I -S -B replay_tier1_zero_glpk.py        # single-core
   python3 -I -S -B replay_tier1_zero_glpk.py 3      # 3 workers
   ```
4. **Verify Lean 4.34.1 integer-scaled kernels (ZERO Mathlib download):**
   ```bash
   cd lean_bundle && lake --wfail build && lake env leanchecker -v --fresh Tao102dTier1
   ```
5. **Verify 50-digit Analytic Lemma B (`mpmath` + `sympy`) and rebuild PDF (Tectonic 0.17.0):**
   ```bash
   python3 -B verify_lemma_b_analytic.py
   cd paper && TZ=UTC SOURCE_DATE_EPOCH=1797508800 tectonic main.tex
   ```

## Scope & Trust Boundary

See Table 3 in `paper/main.tex` for the explicit component-by-component trust boundary for Theorem 1 (arbitrarily oriented congruent regular icosahedra in $\mathbb{R}^3$):

- **Unchanged formal inputs:** Flyspeck's nonlinear inequalities, `UPFZBZM`, `WMLNYMD`, and the `19,715`-hypermap Isabelle/HOL archive (commit `3294871`).
- **Source-audited paper proof (NOT a full HOL Light or Lean formalization):** The fixed-$N$ adaptation of Flyspeck ($N \ge 13$, $T = 11.9996905$, $\mathrm{tgt} = 1.541$) and the geometric branch-path bridge are source-audited pen-and-paper adaptations checked against the Flyspeck HOL Light sources, not re-executed inside the HOL Light kernel.
- **Certified in pure integer arithmetic:** All 19,715 archive hypermaps / 43,194 terminal LP leaves (`replay_tier1_zero_glpk.py`), plus all `>60`-digit exact rational constants, fixed-$N$ bridge margins, and the Euclidean face-adjacency isomorphism (`verify_constants_exact.py`).
- **Verified in pure-`Init` Lean 4.34.1:** The discrete combinatorial and integer-scaled arithmetic kernels and fixed-$N$ numerical bridges in `lean_bundle/` (`lake --wfail build`, `leanchecker -v --fresh`, zero `sorry`, zero `native_decide`).
- **50-digit interval arithmetic:** Analytic Lemma B (`N = 12`) in `verify_lemma_b_analytic.py`.
- **Strictly outside Theorem 1:** The unformalized Tier 2 numerical follow-up (§6, `squanderTarget = 15495`) and the alternative `InnerShell` argument are explicitly excluded from Theorem 1.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
