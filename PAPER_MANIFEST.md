# Paper Verification Manifest — 4D $SU(N)$ Lattice Yang–Mills (Phase 1 Multiscale Arc)

> **Tag**: `[Infrastructure]`  
> **Primary Lean 4 Entrypoint**: [`lean/YangMillsMassGap/PaperCrownJewels.lean`](lean/YangMillsMassGap/PaperCrownJewels.lean)  
> **Fast Sub-Manifests (< 120 s kernel replay each)**:
> - [`lean/YangMillsMassGap/Research/CrownJewelsPart1_SingleScaleAndFibers.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart1_SingleScaleAndFibers.lean) (Sections I & II — 8,272 project decls, ~58 s)
> - [`lean/YangMillsMassGap/Research/CrownJewelsPart2_TwoScale4D.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart2_TwoScale4D.lean) (Section III — 7,685 project decls, ~50 s)
> - [`lean/YangMillsMassGap/Research/CrownJewelsPart3_RGTrichotomy.lean`](lean/YangMillsMassGap/Research/CrownJewelsPart3_RGTrichotomy.lean) (Section IV — 8,432 project decls, ~115 s)  
> **Toolchain**: Lean `v4.36.0` / Mathlib4 `v4.36.0` (pinned in `lean/lean-toolchain` and `lean/lakefile.toml`)  
> **Axiom Footprint**: `[propext, Classical.choice, Quot.sound]` only across all 14 exported theorems (zero `sorry`, zero custom axioms, zero `opaque`/`unsafe`/`native_decide`).

This manifest consolidates and re-exports the 12 verified theorems (plus a simultaneous concrete non-vacuity witness) from our Phase 1 formalization of finite-volume 4D $SU(N)$ Wilson lattice gauge theory. It makes **zero new mathematical claims** beyond the underlying hash-pinned modules in `data/statement-hashes.json` and explicitly documents the coupling regime, boundary conditions, $(|\Lambda|, N)$-uniformity, and remaining open frontier of every theorem.

---

## 1. One-Line Referee Verification Commands

Run all commands from the repository root.

### A. Build the full flagship manifest
```bash
cd lean && lake build YangMillsMassGap.PaperCrownJewels
```

### B. Full Lean 4 kernel replay (`Kernel.Environment.replay`) + axiom audit (10,599 project decls, ~129 s)
```bash
cd lean && lake env lean --run CheckLemma.lean \
  YangMillsMassGap.PaperCrownJewels \
  YangMillsMassGap.PaperCrownJewels.verify_part1 \
  YangMillsMassGap.PaperCrownJewels.Stmt_CrownJewelsPart1
```
Expected header output:
```text
PASS: `YangMillsMassGap.PaperCrownJewels.verify_part1` verified against `YangMillsMassGap.PaperCrownJewels.Stmt_CrownJewelsPart1`.
REPLAY: verified (10599 project decls)
EXPECTED_MOD: YangMillsMassGap.Research.CrownJewelsPart1_SingleScaleAndFibers
AXIOMS: [propext, Classical.choice, Quot.sound]
```
*(Because `CheckLemma.lean` replays every project declaration in the entire transitive import closure of `<ModuleName>` — all 73 project modules / 10,599 declarations of `PaperCrownJewels` — a single passing run kernel-verifies every theorem imported by `PaperCrownJewels.lean`. You can also substitute `verify_part2`/`Stmt_CrownJewelsPart2` or `verify_part3`/`Stmt_CrownJewelsPart3`.)*

### C. Modular fast sub-manifest replays (< 120 s each, matching `tools/check-lean.mjs`'s 120 s budget)
```bash
# Part 1 — Single-Scale Obstructions & Compact Fiber Dichotomy (8,272 decls, ~58 s)
cd lean && lake env lean --run CheckLemma.lean \
  YangMillsMassGap.Research.CrownJewelsPart1_SingleScaleAndFibers \
  YangMillsMassGap.PaperCrownJewels.SingleScaleObstructions.frozen_single_scale_baseline \
  YangMillsMassGap.Research.SingleScaleBaseline.Stmt_SingleScaleBaseline

# Part 2 — Multiscale 4D Functional Inequalities & Helffer–Sjöstrand Bridges (7,685 decls, ~50 s)
cd lean && lake env lean --run CheckLemma.lean \
  YangMillsMassGap.Research.CrownJewelsPart2_TwoScale4D \
  YangMillsMassGap.PaperCrownJewels.verify_part2_against_W1505 \
  YangMillsMassGap.Research.TwoScalePoincareHSBridge4D.Stmt_TwoScalePoincareHSBridge4D

# Part 3 — Dual Super-Filter & Scale-Doubling a → 2a RG Trichotomy (8,432 decls, ~115 s)
cd lean && lake env lean --run CheckLemma.lean \
  YangMillsMassGap.Research.CrownJewelsPart3_RGTrichotomy \
  YangMillsMassGap.PaperCrownJewels.SuperFilterAndRGTrichotomy.scale_doubling_coarse_stiffness_trichotomy \
  YangMillsMassGap.Research.CoarseStiffnessTrichotomyRG.Stmt_CoarseStiffnessTrichotomyRG
```

### D. Complete axiom check across all 14 exported theorems
```bash
cd lean && lake env lean --stdin <<'EOF'
import YangMillsMassGap.PaperCrownJewels
open YangMillsMassGap.PaperCrownJewels
#print axioms SingleScaleObstructions.single_scale_hessian_sharpening_37_17
#print axioms SingleScaleObstructions.universal_single_scale_piflux_ceiling_32
#print axioms SingleScaleObstructions.temporal_axial_dobrushin_2x_widening
#print axioms SingleScaleObstructions.temporal_axial_be_break
#print axioms SingleScaleObstructions.frozen_single_scale_baseline
#print axioms CompactFiberDichotomy.su2_well_conditioned_poincare_vs_lsi_dichotomy
#print axioms CompactFiberDichotomy.sun_frustrated_double_well_exp_collapse
#print axioms Multiscale4DFunctionalInequalities.fourD_chromatic_8color_exact_disintegration
#print axioms Multiscale4DFunctionalInequalities.two_scale_conditional_lsi_and_peierls_bridge
#print axioms Multiscale4DFunctionalInequalities.two_scale_poincare_helffer_sjostrand_4D_bridge
#print axioms SuperFilterAndRGTrichotomy.dual_superfilter_coarse_marginal_isolation
#print axioms SuperFilterAndRGTrichotomy.scale_doubling_coarse_stiffness_trichotomy
#print axioms SuperFilterAndRGTrichotomy.crown_jewels_simultaneous_nonvacuity_witness
#print axioms paper_crown_jewels
EOF
```

### E. Repository anti-cheat, hash-pin, and DAG test suite
```bash
node tests/verify-all.mjs
```

---

## 2. Crown-Jewel Theorem Index & Scope Matrix

All statement hashes below are pinned in [`data/statement-hashes.json`](data/statement-hashes.json) (SHA-256 over the canonical Lean kernel DAG emitted by `CheckLemma.lean`).

### Section I — `SingleScaleObstructions` (Frozen Single-Scale Baseline)

| # | Manifest Alias (`YangMillsMassGap.PaperCrownJewels.SingleScaleObstructions.*`) | Source Ticket & Module | Pinned SHA-256 Statement Hash | Concrete Mathlib Grounding | Boundary Conditions | Coupling Regime | $(|\Lambda|, N)$-Uniformity & Exact Scope |
|---|---|---|---|---|---|---|---|
| 1 | `single_scale_hessian_sharpening_37_17` | `YM-W818` · `OrthantCornerHessianSharpening` | `d971a193f88aa161d34263143aea15032b4e2ec0497c19d9707f266d50998c4e` | `Defs.wilsonPlaquetteDensity`, `SUNHaar.sunHaarMeasure N`, 4-corner orthant Frobenius bound in `g₁` metric | Open `SymmetricBox Λ` (free BC) | Strong coupling: $0 \le \beta < N^2 / (4(3+\sqrt{57})) \approx N^2 / 42.20$ (plaquette orthant bound $N^2/37.17$) | Uniform in $|\Lambda|$ for fixed $N \ge 2$; frozen baseline |
| 2 | `universal_single_scale_piflux_ceiling_32` | `YM-W820` · `UniversalSingleScalePiFluxCeiling` | `32889f59cc000b32dbb94650853c9acef6ce193e8b6e8238b8cfe362cde13259` | Explicit $\pi$-flux configs & horizontal $X \in \mathfrak{su}(N)$ on `FiniteBoxConfig N Λ` and `V3.PerConfigV3 N Λ`; local gauge-invariant `C³` O'Neill $\Gamma_2$ observable | Both open `SymmetricBox Λ` & periodic `V3.PerTorusV3 Λ` | Obstruction for all $\beta > N^2 / 32$ (exact on every periodic torus; asymptotic as $L \to \infty$ on open boxes) | Universal obstruction across all $N \ge 2$ and all finite $\Lambda$; blocks single-scale BE as $\beta \to \infty$ |
| 3 | `temporal_axial_dobrushin_2x_widening` | `YM-W1020` · `TemporalAxialDobrushin4D` | `39dee68355378717e8719ab3059de836b3d78c0ef17f5e408f7ca4d0155be38c` | Concrete product Haar on `MultiSliceConfig N Λ`, gauge-fixing identity with `Defs.boxWilsonExpectation`, Dobrushin TV contraction (12 co-plaquettes/link), `L²` transfer-operator spectral gap | Open `SymmetricBox Λ` (free BC; $U_0 = I$ forest, no Polyakov loops) | Strong coupling: $14 \cdot c_1(N,\beta) < 1$ (covers $\beta < \operatorname{arctanh}(1/14)$ uniformly in $N \ge 2$ and $\beta = 0.10$ at $N = 2$) | Uniform clustering rate $m_{\text{ax}} > 0$, infinite-volume uniqueness, and $L_s$-uniform transfer gap |
| 4 | `temporal_axial_be_break` | `YM-W819` · `TemporalAxialBakryEmeryBreak` | `05b64004d42c97d2a564486f982581bba994390a599a5a0e666c79f0519f9b0c` | `axialWilsonMeasure N β Λ`, intrinsic `axialGamma`, exact `Defs.wilsonOSConnectedTwoPoint` gauge-fixing identity, weighted HS decay | Open `SymmetricBox Λ` (free BC, $U_0 = I$) | Strong coupling: $0 \le \beta < N^2 / (4(4+2\sqrt{7})) \approx N^2 / 37.166$ | Uniform in $|\Lambda|$ for fixed $N \ge 2$; surpasses ungauged `YM-W818` |
| 5 | `frozen_single_scale_baseline` | `YM-W1501` · `SingleScaleBaseline` | `d5b3e1e3912060947c64892b62b715c1c9ce295a3bab2b81983242769df0266a` | Consolidated bundle of `YM-W818/819/820/1020` + `Defs`/`V3Defs` & `g₁`/Frobenius alignments + measure-preserving axial gauge-fixing equivalences | Open `SymmetricBox` + periodic `V3.PerTorusV3` (`YM-W820`) | Strong coupling + universal $\beta > N^2/32$ ceiling | Consolidates frozen single-scale baseline |

### Section II — `CompactFiberDichotomy` (Single-Link Compact-Group Fiber Analysis)

| # | Manifest Alias (`YangMillsMassGap.PaperCrownJewels.CompactFiberDichotomy.*`) | Source Ticket & Module | Pinned SHA-256 Statement Hash | Concrete Mathlib Grounding | Boundary Conditions | Coupling Regime | $(|\Lambda|, N)$-Uniformity & Exact Scope |
|---|---|---|---|---|---|---|---|
| 6 | `su2_well_conditioned_poincare_vs_lsi_dichotomy` | `YM-W1504` · `ChromaticDecimationTwoScaleLSI4D` | `dad65ae4c634faf97936dcb8008cc4f4b5e84ec5478cbc29b991b00c56d028cc` | Exact 1D Weyl radial marginal `su2RadialMeasure κ` ($\propto \sin^2\theta\,e^{\kappa\cos\theta}\,d\theta$ on $[0,\pi]$) & small-field `su2RadialSFMeasure κ` on $[0,\pi/2]$ | Single-link conditioned fiber ($N = 2$) | Weak coupling / large $\kappa$: BE fails at $2\pi/3$ ($\kappa > 16/3$); global Poincaré $\ge \kappa/256$ ($\kappa \ge 1$); global LSI ceiling $\le 10^9$ ($\kappa \ge 12$); small-field LSI $\ge \kappa/3$ ($\kappa \ge 1$) | Independent of $|\Lambda|$ once conditioned on coarse staple $M_e$; exact $N = 2$ class-function radial marginal |
| 7 | `sun_frustrated_double_well_exp_collapse` | `YM-W1504` · `ChromaticDecimationTwoScaleLSI4D` (+ `ChromaticEvenNBarrierHelper`) | `dad65ae4c634faf97936dcb8008cc4f4b5e84ec5478cbc29b991b00c56d028cc` | Concrete `singleLinkFiberMeasure N β M` on `Matrix.specialUnitaryGroup (Fin N) ℂ`, `sunGammaIntrinsic N`, explicit 6-staple witnesses $A_{\text{odd}}$ (odd $N \ge 3$) and $A_{\text{even}}$ (even $N \ge 4$) | Single-link conditioned fiber | All $\beta \ge 0$; singular $M=0$ collapses to flat Haar ($\Theta(N)$, $\beta$-independent); frustrated $N \ge 3$ has barrier $\Delta E \ge 3/10$ and Poincaré/LSI $\le C_N e^{-\frac{3}{20}\beta/N}$ | Independent of $|\Lambda|$; holds for all $N \ge 2$ (singular) and all $N \ge 3$ (frustrated double-well collapse with $N$-dependent $C_N > 0$) |

### Section III — `Multiscale4DFunctionalInequalities` (4D Two-Scale Architecture & HS Bridges)

| # | Manifest Alias (`YangMillsMassGap.PaperCrownJewels.Multiscale4DFunctionalInequalities.*`) | Source Ticket & Module | Pinned SHA-256 Statement Hash | Concrete Mathlib Grounding | Boundary Conditions | Coupling Regime | $(|\Lambda|, N)$-Uniformity & Exact Scope |
|---|---|---|---|---|---|---|---|
| 8 | `fourD_chromatic_8color_exact_disintegration` | `YM-W1504` · `ChromaticDecimationTwoScaleLSI4D` | `dad65ae4c634faf97936dcb8008cc4f4b5e84ec5478cbc29b991b00c56d028cc` | Concrete `boxWilsonMeasure N β Λ`, `chromaticSplitEquiv N Λ c`, exact product kernel `chromaticFluctKernel N β Λ c U_c`, `SatisfiesProdFiberLSI` | Open `SymmetricBox Λ` (free BC) | **All** $\beta \in \mathbb{R}$ | Exact for all $\Lambda$ and all $N$; disproves naive site-checkerboard; zero volume loss in product fiber LSI tensorization |
| 9 | `two_scale_conditional_lsi_and_peierls_bridge` | `YM-W1503` · `TwoScaleConditionalLSIStep` + `YM-W1504` | `631211a3b793c27239e73514d5cc4491e24a0a8c3193e8d26826836839c84116` (`W1503`), `dad65ae4c634faf97936dcb8008cc4f4b5e84ec5478cbc29b991b00c56d028cc` (`W1504`) | `relEntropy` chain rule, 2D Gaussian/cosine `saddleMeasure β` ($\pi$-flux saddle bypass), `chromatic_two_scale_global_lsi_of_coarse_hypothesis` & `peierls_small_field_splitting` on `boxWilsonMeasure N β Λ` | Open `SymmetricBox Λ` (free BC) + 2D toy saddle on $\mathbb{R}^2$ | All $\beta > 0$ (toy saddle bypasses BE failure at $\beta > 1$); exact conditional 4D LSI & Peierls split for all $\beta \in \mathbb{R}$ | Volume-uniform in $|\Lambda|$ **iff** coarse-marginal LSI $\gamma_{\text{coarse}}$, fiber $\gamma_{\text{fluct}}$, and cross-coupling $(C_X, C_Y)$ are $|\Lambda|$-uniform |
| 10 | `two_scale_poincare_helffer_sjostrand_4D_bridge` | `YM-W1505` · `TwoScalePoincareHSBridge4D` + `YM-W806` · `UnconditionalHelfferSjostrand4D` + `YM-W807` · `UnconditionalPerTorusV3HSDecay` | `30e890a40f2ffa1d6b902487f08df05331af896e2794fcf65241539f4f309d8c` (`W1505`), `a4dba8beb8788c52f50814a1a89db65a47fb70d93fdc256c3b76afa71217668b` (`W806`), `7ed720938f60d0ec616a128190511273789ea6eff57909c054674ff748f85b95` (`W807`) | Chromatic Law of Total Variance & zero-loss fiber Poincaré on `boxWilsonMeasure N β Λ`, 2×2 block Schur complement on `EuclideanSpace ℝ`, polynomial Langevin core density, Galerkin Witten-Laplacian 1-form coercivity on both `SymmetricBox Λ` and `V3.PerTorusV3 Λ`, piecewise BBD Polchinski LSI (`S : Finset ℝ`) | **Both** open `SymmetricBox Λ` (free BC) & periodic `V3.PerTorusV3 Λ` (including iterated $\lim_{L_s\to\infty}\lim_{L_t\to\infty}$) | Total variance, fiber Poincaré, and polynomial Langevin core density hold for **all** $\beta \ge 0$; unconditional weighted HS & OS decay hold on $0 \le \beta < N^2 / 48$; large-$\beta$ global Poincaré conditional on coarse marginal $\lambda_{\text{coarse}} > 0$ | Strong-coupling HS & OS decay are strictly $|\Lambda|$-uniform (and survive V3 thermodynamic limit); two-scale global Poincaré is $|\Lambda|$-uniform iff $\lambda_{\text{coarse}}, \lambda_{\text{fluct}}, (C_X, C_Y)$ are $|\Lambda|$-uniform |

### Section IV — `SuperFilterAndRGTrichotomy` (Super-Filters, `a → 2a` Trichotomy & Concrete Witnesses)

| # | Manifest Alias (`YangMillsMassGap.PaperCrownJewels.SuperFilterAndRGTrichotomy.*`) | Source Ticket & Module | Pinned SHA-256 Statement Hash | Concrete Mathlib Grounding | Boundary Conditions | Coupling Regime | $(|\Lambda|, N)$-Uniformity & Exact Scope |
|---|---|---|---|---|---|---|---|
| 11 | `dual_superfilter_coarse_marginal_isolation` | `YM-W1504` + `YM-W1407` · `FiveDimSUNCoulombSuperFilter` | `dad65ae4c634faf97936dcb8008cc4f4b5e84ec5478cbc29b991b00c56d028cc` (`W1504`), `1a16803931f53750de4cd51b5f5afbfdf60ae38b02fc7106ed925f8396070099` (`W1407`) | 5D `SymmetricBox5` Wilson gauge theory (5D OS reflection positivity, strong-coupling area law, $\pi$-flux ceiling), 10-color `Fin 5 × Bool` & 8-color `Fin 4 × Bool` plaquette-disjointness, `QuantumTheory.{0}` gapless 5D Coulomb witness ($t^{-5}/t^{-10}$ decay), `U(1)` cell Hessian | Open 4D `SymmetricBox` & 5D `SymmetricBox5` + continuum `QuantumTheory.{0}` witness | All $\beta \ge 0$ (fluctuation filters); 5D strong-coupling area law vs. 5D weak-coupling gapless Coulomb phase | Holds for all $N \ge 2$; proves $\gamma_{\text{eff}} \le \gamma_{\text{coarse}}/C_X$, isolating any positive mass gap strictly to the coarse marginal |
| 12 | `scale_doubling_coarse_stiffness_trichotomy` | `YM-W1506` · `CoarseStiffnessTrichotomyRG` | `fc8df028839da78617345a17a85a8c27b70ffe50495719ea701c6a7703f080e3` | $2^d$-cell quadratic & nonlinear $SU(N)$ $2\times 2$ Wilson holonomy matching (`expSU`), 4D `U(1)` torus `T_M^4` ($M \ge 3$) Bochner–Weitzenböck decoupling & shift-invariant $S^1$ Haar integral, explicit Pauli commutator $[T_1,T_2]=T_3\neq 0$ in $\mathfrak{su}(N)$, `YM-W916` 12:1 paramagnetic coefficient $b_0(N)=11N/(48\pi^2)$ | Periodic 4D torus $T_M^4$ ($M \ge 3$) + single $2^d$ scale-doubling cell | Tree-level filter $\beta_{\text{tree}}(2a)=2^{d-4}\beta$ for all $\beta > 0$, $d \in \{2,3,4,5\}$; one-loop stiffness shift $\Delta\beta_{\text{1-loop}}^{SU(N)}(a\to 2a) = -\frac{11 N^2}{12\pi^2}\log 2 < -N^2/20 < 0$ is a single-step perturbative weak-coupling calculation | Uniform in $N \ge 2$ as $\Theta(N^2)$; strict three-way ordering $\beta_{\text{eff}}^{SU(N)}(2a) < \beta_{\text{eff}}^{U(1)}(2a) = \beta < \beta_{\text{tree}}^{5D}(2a) = 2\beta$ |
| 13 | `crown_jewels_simultaneous_nonvacuity_witness` | Consolidated across `YM-W1501`, `YM-W1503`, `YM-W1504`, `YM-W1505`, `YM-W1506` | Covered by component pins above | Explicit finite witnesses on `box22` ($L = 2$, open and periodic `V3.PerConfigV3`), single-link $SU(N)$ fibers ($N \in \{2,3,4\}$), `su2RadialMeasure 30`, `saddleMeasure 10`, and explicit $\beta = 10$ RG coupling brackets | Open `box22` + arbitrary periodic `V3.PerTorusV3 Λ` | $\beta \in \{1/24, 1/20, 1/10, 1/4, 2, 10\}$, $\kappa = 30$, $N \in \{2, 3, 4\}$ | Confirms non-vacuity of hypotheses across all four sections simultaneously |

---

## 3. Quarantine & Integrity Audit

- **Transitive Import Closure**: `YangMillsMassGap.PaperCrownJewels` depends on **73 project modules** (`10,599` project declarations replayed by the Lean 4 kernel).
- **Zero `sorry` / Zero Forbidden Tokens**: Automated scan confirms `0` occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `#eval`, `#guard`, `run_cmd`, `initialize`, `simproc`, `meta`, `IO`/`System`, or `set_option debug.*` across all 4 manifest files (including inside comments) and `0` `sorry`s anywhere in the 73-module import closure.
- **Quarantined WIP Modules Strictly Excluded**:
  - `YangMillsMassGap.Research.UnconditionalWilsonLSI4DFullBE` (`YM-W812`, frozen WIP) — **not imported**
  - `YangMillsMassGap.Research.SUNFrustratedDoubleWellAndAxialLSI` (`YM-W1403`, frozen WIP) — **not imported**
  - Unverified `YM-W902`–`YM-W920` stubs — **not imported**
- **Sacred Files Untouched**: Zero modifications to `Defs.lean`, `V3Defs.lean`, `Programs/ContinuumBridgeV3.lean`, `CheckLemma.lean`, `lakefile.toml`, `lean-toolchain`, `tools/check-lean.mjs`, or `.github/*`.

---

## 4. Open Frontier: Wall 2 — Non-Perturbative Coarse Marginal Across $g_K^2 \sim O(1)$

This manifest establishes a complete, kernel-checked foundation for single-scale obstructions, compact-group fiber functional inequalities, exact 4D chromatic two-scale disintegration/composition, and single-step perturbative scale-doubling separation of 4D $SU(N)$ from 5D $SU(N)$ and 4D $U(1)$. **It does not prove the 4D continuum Yang–Mills mass gap ($\Delta > 0$).**

Specifically, the remaining mathematical barrier isolated by Theorems 2, 6, 7, 9, 10, 11, and 12 is **Wall 2**:

1. **Single-scale curvature cannot cross $\beta = N^2 / 32$** (`universal_single_scale_piflux_ceiling_32`), and single-link fibers collapse exponentially on frustrated $N \ge 3$ double-well staples (`sun_frustrated_double_well_exp_collapse`).
2. **Two-scale composition transfers the gap to the coarse marginal** (`two_scale_conditional_lsi_and_peierls_bridge`, `two_scale_poincare_helffer_sjostrand_4D_bridge`, `dual_superfilter_coarse_marginal_isolation`): even with $\Theta(\beta)$ small-field fluctuation stiffness (via global $SU(2)$ Poincaré or small-field LSI), the composite gap is bounded above by $\gamma_{\text{coarse}} / C_X$ (resp. $\lambda_{\text{coarse}} / C_X$).
3. **Perturbative asymptotic freedom vs. non-perturbative crossover**: `scale_doubling_coarse_stiffness_trichotomy` proves the strictly negative one-loop $a \to 2a$ stiffness shift $\Delta\beta_{\text{1-loop}}^{SU(N)} < -N^2/20 < 0$ in the weak-coupling small-field regime, driving the effective coupling $g_k^2 \sim 2N/\beta_k$ upward toward strong coupling. Iterating exact block-spin renormalization-group steps non-perturbatively—controlling large-field polymer activities, Gribov/frustrated regions, and the effective action as the running coupling crosses $g_K^2 \sim O(1)$ into the verified strong-coupling basin ($\beta_K < N^2/48$ of `YM-W806`/`YM-W807` or `YM-W1020`) uniformly in lattice volume $|\Lambda|$ and bare spacing $a \to 0$—remains completely open.
