import YangMillsMassGap.Defs

/-!
# Track 4: Asymptotic Freedom & Weak-Coupling Continuum Bridge (The Unsolved Core)

Bridging the gap from the proven strong-coupling regime (`β ≪ 1`, Track 3) to the
asymptotically free continuum limit (`β → ∞`, `a → 0⁺`) is the central unsolved
barrier of the Yang–Mills Mass Gap Millennium Problem.

Tracks:
- Universal positivity of the one-loop beta coefficient `b₀(N) = 11 N / (24 π²) > 0`
- Dimensional transmutation scaling: `a(β) ≈ Λ⁻¹ exp(-β / (2 N b₀(N)))`
- Physical mass gap transfer lemma: `liminf_{k → ∞} m_lat(k) / a_k ≥ Δ > 0 → HasMassGap Q Δ`
- **The Unsolved Bridge**: Uniform-in-spacing dimensional-transmutation lower bound
  `m_lat(β) ≥ c · exp(-β / (2 N b₀(N)))` across all `β > 0` (no bulk deconfining transition!)
-/

noncomputable section

namespace YangMillsMassGap.Programs.ContinuumBridge

/-- Gap YM-B01: Positivity of the 4D pure Yang–Mills one-loop beta-function coefficient
    `b₀(N) = 11 N / (24 π²) > 0` for all `N ≥ 2` (asymptotic freedom sign). -/
def Stmt_AsymptoticFreedomSign : Prop :=
  ∀ (N : ℕ), 2 ≤ N → 0 < betaCoeff0 N

/-- Gap YM-B02: Continuum Mass Gap Transfer Principle:
    if a `ContinuumYangMillsLimit N` satisfies a uniform physical-unit lower bound
    `∀ᶠ k, Δ * a_k ≤ m_lat(k)` for some `Δ > 0`, then the reconstructed continuum
    theory `L.Q` satisfies `HasMassGap L.Q Δ`. -/
def Stmt_PhysicalGapTransfer : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimit N) (Δ : ℝ),
    0 < Δ →
    (∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ L.latticeMassGap k) →
    HasMassGap L.Q Δ

/-- Gap YM-B03: Dimensional Transmutation Scaling Equivalence:
    along any asymptotically free trajectory `|β_k - 2 N b₀(N) log(1 / a_k)| ≤ C`,
    the lattice spacing `a_k` is bounded above and below by positive constants times
    `exp(-β_k / (2 N b₀(N)))`. -/
def Stmt_DimensionalTransmutation : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimit N),
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ,
        c₁ * Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) ≤ L.spacing k ∧
        L.spacing k ≤ c₂ * Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N))

/-- Gap YM-B04 (THE UNSOLVED BRIDGE — Open Millennium Frontier):
    Absence of a bulk deconfining phase transition / uniform RG lower bound:
    for every `ContinuumYangMillsLimit N`, the lattice mass gap stays bounded below
    by a uniform dimensional-transmutation scale `c · exp(-β_k / (2 N b₀(N)))` as `β_k → ∞`. -/
def Stmt_UniformRGMassGapBridge : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimit N),
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in Filter.atTop,
        c * Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) ≤ L.latticeMassGap k

/-- Gap YM-V2B02 (V2 Non-Vacuous Continuum Mass Gap Transfer):
    Without any assumed `continuum_contraction` field, if the finite-volume Osterwalder–Schrader
    Wilson connected two-point expectations of `L : ContinuumYangMillsLimitV2 N` decay at
    lattice rate `m k ≥ Δ · a_k` (`Δ > 0`), then `L.Q.toQuantumTheory` satisfies `HasMassGap Δ`
    via dense extension from `DenseRange L.embed` and semigroup self-adjointness. -/
def Stmt_PhysicalGapTransfer_V2 : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimitV2 N) (Δ : ℝ) (m : ℕ → ℝ),
    0 < Δ →
    (∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ m k) →
    (∀ (O : L.LocalObs), ∀ᶠ k in Filter.atTop,
      0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O) ∧
      ∀ (n : ℕ),
        @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
          (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
        Real.exp (-(m k) * (n : ℝ)) *
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O)) →
    HasMassGap L.Q.toQuantumTheory Δ

/-- Gap YM-V2B03 (V2 Universal Two-Loop Dimensional Transmutation):
    along any two-loop asymptotically free trajectory of `ContinuumYangMillsLimitV2 N`,
    `a_k` is bounded above and below by positive constants times
    `β_k^{51/121} · exp(-β_k / (2 N b₀(N)))`. -/
def Stmt_TwoLoopDimensionalTransmutation_V2 : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimitV2 N),
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ k in Filter.atTop,
        c₁ * (L.beta k) ^ twoLoopExponent *
            Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) ≤
          L.spacing k ∧
        L.spacing k ≤
          c₂ * (L.beta k) ^ twoLoopExponent *
            Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N))

/-- Gap YM-B04-V2 (V2 UNSOLVED MILLENNIUM FRONTIER — Non-Vacuous Uniform RG Bridge):
    Absence of a bulk deconfining phase transition along the two-loop scaling trajectory:
    the genuine finite-volume `SU(N)` Wilson OS connected two-point expectations decay
    uniformly at lattice rate `m_k ≥ c · β_k^{51/121} · exp(-β_k / (2 N b₀(N)))`. -/
def Stmt_UniformRGMassGapBridge_V2 : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimitV2 N),
    ∃ (c : ℝ) (m : ℕ → ℝ),
      0 < c ∧
      (∀ᶠ k in Filter.atTop,
        c * (L.beta k) ^ twoLoopExponent *
          Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) ≤ m k) ∧
      (∀ (O : L.LocalObs), ∀ᶠ k in Filter.atTop,
        0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) ∧
        ∀ (n : ℕ),
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
          Real.exp (-(m k) * (n : ℝ)) *
            @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O))

/-- Gap YM-V2B04 (V2b Free-BC Slack-Tolerant Continuum Mass Gap Transfer — closes RT2-6):
    Strengthens `Stmt_PhysicalGapTransfer_V2` to allow an arbitrary vanishing finite-volume
    boundary slack `ε k → 0` (eliminating potential free-BC artifacts near `n ~ Lt` on
    `SymmetricBox Λ_k`), while still proving the exact continuum `HasMassGap L.Q.toQuantumTheory Δ`. -/
def Stmt_PhysicalGapTransfer_V2_Slack : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimitV2 N) (Δ : ℝ) (m : ℕ → ℝ),
    0 < Δ →
    (∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ m k) →
    (∀ (O : L.LocalObs), ∃ ε : ℕ → ℝ,
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ k in Filter.atTop,
        0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) ∧
        ∀ (n : ℕ),
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
          Real.exp (-(m k) * (n : ℝ)) *
            @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) + ε k) →
    HasMassGap L.Q.toQuantumTheory Δ

/-- V2b Free-BC Slack-Tolerant Uniform RG Mass Gap Bridge (closes RT2-6):
    allows an observable-dependent vanishing finite-volume boundary slack `ε k → 0`
    along the two-loop scaling trajectory; strictly weaker than `Stmt_UniformRGMassGapBridge_V2`
    yet still completely sufficient for `YangMillsMassGapSUN_V2`. -/
def Stmt_UniformRGMassGapBridge_V2_Slack : Prop :=
  ∀ {N : ℕ} (L : ContinuumYangMillsLimitV2 N),
    ∃ (c : ℝ) (m : ℕ → ℝ),
      0 < c ∧
      (∀ᶠ k in Filter.atTop,
        c * (L.beta k) ^ twoLoopExponent *
          Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) ≤ m k) ∧
      (∀ (O : L.LocalObs), ∃ ε : ℕ → ℝ,
        Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ k in Filter.atTop,
          0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
                (L.evalObs k O) (L.evalObs k O) ∧
          ∀ (n : ℕ),
            @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
            Real.exp (-(m k) * (n : ℝ)) *
              @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
                (L.evalObs k O) (L.evalObs k O) + ε k)

end YangMillsMassGap.Programs.ContinuumBridge
