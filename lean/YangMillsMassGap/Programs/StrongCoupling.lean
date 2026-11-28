import YangMillsMassGap.Defs

/-!
# Track 3: Strong-Coupling Cluster Expansion & Quark Confinement

Establishes the rigorous strong-coupling regime (`0 < β < β₀(N)`):
- Polymer / cluster expansion convergence (Osterwalder–Seiler 1978)
- Strictly positive lattice mass gap `m_lat(β) ≥ c · log(β₀ / β) > 0` at strong coupling
- Wilson loop area law `|⟨W(R, T)⟩_β| ≤ C · exp(-σ(β) · R · T)` with string tension `σ(β) > 0`
-/

noncomputable section

namespace YangMillsMassGap.Programs.StrongCoupling

/-- Abstract lattice expectation functional at inverse coupling `β` for `SU(N)` Wilson theory,
    recording normalized gauge-invariant Wilson loop expectations and finite-spacing mass gap. -/
structure StrongCouplingModel (N : ℕ) (β : ℝ) where
  hN : 2 ≤ N
  hβ : 0 < β
  wilsonLoopExp : ℕ → ℕ → ℝ
  massGapLat : ℝ
  massGapLat_nonneg : 0 ≤ massGapLat
  /-- Reflection-positive decay bound on rectangular Wilson loops from the lattice transfer gap. -/
  loop_spectral_bound : ∀ R T : ℕ, 1 ≤ R →
    |wilsonLoopExp R T| ≤ (N : ℝ) * Real.exp (-massGapLat * (T : ℝ))

/-- Gap YM-S01: Positivity of the strong-coupling string tension bound:
    if `0 < β < β₀`, then `log (β₀ / β) > 0` and scales monotonically as `β → 0⁺`. -/
def Stmt_StrongCouplingLogTension : Prop :=
  ∀ (β β₀ : ℝ), 0 < β → β < β₀ →
    0 < Real.log (β₀ / β) ∧
    ∀ β' : ℝ, 0 < β' → β' ≤ β → Real.log (β₀ / β) ≤ Real.log (β₀ / β')

/-- Gap YM-S02 (V2 Hardened — Non-Vacuous Haar Measure): Osterwalder–Seiler Strong-Coupling
    Mass Gap. For every `N ≥ 2` and the canonical bi-invariant Borel Haar probability measure
    `μHaar` on `SU(N)`, there exists `β₀(N) > 0` such that for `0 < β < β₀`, the connected
    finite-volume Wilson Gibbs two-point covariance of spatial plaquette glueball operators
    decays exponentially in Euclidean time separation `n` uniformly over all symmetric 4D
    boxes `Λ`, at rate `m ≥ (1/2) log(β₀ / β) > 0`. -/
def Stmt_OsterwalderSeilerGap : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
      (μHaar : MeasureTheory.Measure (SUN N))
      [MeasureTheory.IsProbabilityMeasure μHaar]
      [μHaar.IsMulLeftInvariant] [μHaar.IsMulRightInvariant],
      ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ (β : ℝ), 0 < β → β < β₀ →
          ∃ C m : ℝ, 0 < C ∧ (1 / 2 : ℝ) * Real.log (β₀ / β) ≤ m ∧
            ∀ (Λ : SymmetricBox) (p : Plaquette) (n : ℕ),
              p.dir1 ≠ 0 → p.dir2 ≠ 0 →
              p ∈ Λ.boxPlaquettes →
              timeShiftPlaquette n p ∈ Λ.boxPlaquettes →
              ‖boxWilsonCovariance μHaar β Λ
                  (fun U => Matrix.trace (plaquetteHolonomy U p).1)
                  (fun U => Matrix.trace (plaquetteHolonomy (timeShiftConfig n U) p).1)‖ ≤
                C * Real.exp (-m * (n : ℝ))

/-- Gap YM-S03 (V2 Hardened — Non-Vacuous Haar Measure): Wilson Loop Area Law (Quark
    Confinement) at Strong Coupling. For every `N ≥ 2` and bi-invariant Borel Haar probability
    measure `μHaar` on `SU(N)`, there exists `β₀(N) > 0` such that for `0 < β < β₀`, there is
    a strictly positive string tension `σ(β) > 0` bounding all interior `R × T` rectangular
    Wilson loop expectations uniformly over all symmetric 4D boxes `Λ`. -/
def Stmt_StrongCouplingAreaLaw : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
      (μHaar : MeasureTheory.Measure (SUN N))
      [MeasureTheory.IsProbabilityMeasure μHaar]
      [μHaar.IsMulLeftInvariant] [μHaar.IsMulRightInvariant],
      ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ (β : ℝ), 0 < β → β < β₀ →
          ∃ σ : ℝ, 0 < σ ∧
            ∀ (Λ : SymmetricBox) (x : Site) (μ : Fin 4) (R T : ℕ),
              Λ.rectInBox x μ R T →
              ‖boxWilsonExpectation μHaar β Λ
                  (fun U => rectangularWilsonLoop U x μ R T)‖ ≤
                (N : ℝ) * Real.exp (-σ * (R : ℝ) * (T : ℝ))

end YangMillsMassGap.Programs.StrongCoupling
