# 4D $SU(N)$ Lattice Yang–Mills — Phase 1 Multiscale Formalization (Lean 4)

A self-contained, machine-checked Lean 4 (`v4.36.0` / Mathlib4 `v4.36.0`) formalization of single-scale curvature obstructions, compact-group single-link fiber functional inequalities, exact 4D chromatic two-scale disintegration and Poincaré/LSI composition, unconditional strong-coupling Helffer–Sjöstrand decay on open boxes and periodic 4-tori, dual super-filters (4D $U(1)$ and 5D $SU(N)$), and the one-loop $a \to 2a$ scale-doubling coarse effective stiffness trichotomy for 4D $SU(N)$ Wilson lattice gauge theory. All 14 exported theorems in [`YangMillsMassGap.PaperCrownJewels`](lean/YangMillsMassGap/PaperCrownJewels.lean) are verified by full Lean 4 kernel replay (`CheckLemma.lean`, 10,599 project declarations) using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms.

> **Scope & Honest Open Frontier**
>
> **This library does NOT prove the 4D continuum Yang–Mills mass gap ($\Delta > 0$).**
> Specifically, the formalization proves that:
> 1. Single-scale Bakry–Émery curvature hits a universal $\pi$-flux ceiling at $\beta < N^2 / 32$ (`universal_single_scale_piflux_ceiling_32`), and frustrated $N \ge 3$ single-link fibers suffer exponential Poincaré/LSI collapse (`sun_frustrated_double_well_exp_collapse`).
> 2. Exact 4D chromatic two-scale LSI and Poincaré reductions isolate any positive global gap strictly to the coarse marginal $\Pi_* \mu$ (`two_scale_conditional_lsi_and_peierls_bridge`, `two_scale_poincare_helffer_sjostrand_4D_bridge`, `dual_superfilter_coarse_marginal_isolation`).
> 3. The $a \to 2a$ scale-doubling stiffness shift $\Delta\beta_{\text{1-loop}}^{SU(N)} = -\frac{11 N^2}{12\pi^2}\log 2 < -N^2/20 < 0$ (`scale_doubling_coarse_stiffness_trichotomy`) is a single-step perturbative weak-coupling calculation.
>
> Iterating exact block-spin renormalization-group steps non-perturbatively across the crossover $g_K^2 \sim O(1)$ (**Wall 2**) uniformly in $|\Lambda|$ and $a \to 0$ remains open.

## Quickstart Verification

Prerequisites: [`elan`](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from [`lean/lean-toolchain`](lean/lean-toolchain)) and Node.js `>= 20` (for the anti-cheat test suite).

```bash
# 1. Fetch precompiled Mathlib4 v4.36.0 cache and build the flagship manifest
cd lean
lake exe cache get
lake build YangMillsMassGap.PaperCrownJewels

# 2. Run full Lean 4 kernel replay (10,599 project declarations, ~2 min) & axiom audit
lake env lean --run CheckLemma.lean \
  YangMillsMassGap.PaperCrownJewels \
  YangMillsMassGap.PaperCrownJewels.verify_part1 \
  YangMillsMassGap.PaperCrownJewels.Stmt_CrownJewelsPart1

# 3. Run the anti-cheat & statement-hash verification unit suite (from repo root)
cd ..
node tests/verify-all.mjs
```

Expected `CheckLemma.lean` header output:
```text
PASS: `YangMillsMassGap.PaperCrownJewels.verify_part1` verified against `YangMillsMassGap.PaperCrownJewels.Stmt_CrownJewelsPart1`.
REPLAY: verified (10599 project decls)
EXPECTED_MOD: YangMillsMassGap.Research.CrownJewelsPart1_SingleScaleAndFibers
AXIOMS: [propext, Classical.choice, Quot.sound]
```

## Documentation & Paper

- **Complete Theorem Index, SHA-256 Statement Hashes, Scope Matrix, and Modular Replay Commands**: [`PAPER_MANIFEST.md`](PAPER_MANIFEST.md)
- **Manuscript**: [`paper/yangmills-phase1.pdf`](paper/yangmills-phase1.pdf) (source: [`paper/paper.tex`](paper/paper.tex), bibliography: [`paper/references.bib`](paper/references.bib))
- **Flagship Lean 4 Entrypoint**: [`lean/YangMillsMassGap/PaperCrownJewels.lean`](lean/YangMillsMassGap/PaperCrownJewels.lean)
- **Modular Sub-Manifests** (< 120 s kernel replay each):
  - [`CrownJewelsPart1_SingleScaleAndFibers.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart1_SingleScaleAndFibers.lean) — Single-scale obstructions & compact fiber dichotomy
  - [`CrownJewelsPart2_TwoScale4D.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart2_TwoScale4D.lean) — 4D chromatic disintegration, two-scale LSI/Poincaré, and unconditional Helffer–Sjöstrand bridges
  - [`CrownJewelsPart3_RGTrichotomy.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart3_RGTrichotomy.lean) — Dual super-filter isolation & scale-doubling $a \to 2a$ stiffness trichotomy

## License

Released under the [MIT License](LICENSE).
