module

public import PaperFormalization.Internal.Section7MainStatementsHelpers

/-! # Section7MainDilBDefs

The dilation constants of Theorem 1.2: abbreviations of Theorem 1.2's `let`s for the μ-configuration (`Ω = B_{5/μ}`,
`D i = B_{1/μ}(±(1/μ + ε/2)eₙ)`, `U`, `h_μ`, the narrow region) and the membership law
`x ∈ U_μ(ε) ↔ μx ∈ U₁(με)` of the dilation `x ↦ μx`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- `Ω = B_{5/μ}` of the μ-configuration (Theorem 1.2's `Ω`). -/
noncomputable abbrev t7DilΩ (n : ℕ) (μ : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / μ), Metric.isOpen_ball⟩

/-- `D i = B_{1/μ}(±(1/μ + ε/2)eₙ)` of the μ-configuration (Theorem 1.2's `D`). -/
noncomputable abbrev t7DilD (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) :
    Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
  ⟨Metric.ball ((if i = 0 then 1 / μ + ε / 2 else -(1 / μ + ε / 2)) • t7eN n hn) (1 / μ),
    Metric.isOpen_ball⟩

/-- `U = Ω \ closure (D 0 ∪ D 1)` of the μ-configuration (Theorem 1.2's `U`). -/
noncomputable abbrev t7DilU (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (t7DilΩ n μ : Set (EuclideanSpace ℝ (Fin n))) \
    closure ((t7DilD n hn μ ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7DilD n hn μ ε 1)

/-- `h_μ(s) = 1/μ − √(1/μ² − s²)` (Theorem 1.2's `hgr`). -/
noncomputable abbrev t7DilHgr (μ : ℝ) : ℝ → ℝ := fun s => 1 / μ - Real.sqrt ((1 / μ) ^ 2 - s ^ 2)

/-- The narrow region of the μ-configuration (Theorem 1.2's `narrow`). -/
noncomputable abbrev t7DilNarrow (n : ℕ) (hn : 2 ≤ n) (μ ε r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ t7DilU n hn μ ε | t7xp n hn x < 1 / μ ∧ -ε / 2 - t7DilHgr μ (t7xp n hn x) < x (t7iN n hn) ∧
    x (t7iN n hn) < ε / 2 + t7DilHgr μ (t7xp n hn x) ∧ t7xp n hn x < r}

theorem section7_dilB_mem_ball_iff {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (x c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : x ∈ Metric.ball c (r / μ) ↔ μ • x ∈ Metric.ball (μ • c) r := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_smul₀, Real.norm_of_nonneg hμ.le, lt_div_iff₀ hμ,
    mul_comm]

theorem section7_dilB_mem_closedBall_iff {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    x ∈ Metric.closedBall c (r / μ) ↔ μ • x ∈ Metric.closedBall (μ • c) r := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_smul₀, Real.norm_of_nonneg hμ.le,
    le_div_iff₀ hμ, mul_comm]

theorem section7_dilB_U_eq (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) (hμ : 0 < μ) :
    t7DilU n hn μ ε = Metric.ball 0 (5 / μ) \
      (Metric.closedBall ((1 / μ + ε / 2) • t7eN n hn) (1 / μ) ∪
        Metric.closedBall ((-(1 / μ + ε / 2)) • t7eN n hn) (1 / μ)) := by
  have hμ1 : (1 / μ) ≠ 0 := (one_div_pos.mpr hμ).ne'
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [t7DilU, t7DilΩ, t7DilD, TopologicalSpace.Opens.coe_mk, ↓reduceIte, h1,
    closure_union, closure_ball _ hμ1]

theorem section7_dilB_U1_eq (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    t7U n hn ε = Metric.ball 0 5 \
      (Metric.closedBall ((1 + ε / 2) • t7eN n hn) 1 ∪
        Metric.closedBall ((-(1 + ε / 2)) • t7eN n hn) 1) := by
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [t7U, t7Ω, t7D, TopologicalSpace.Opens.coe_mk, ↓reduceIte, h1,
    closure_union, closure_ball _ one_ne_zero]

/-- The dilation `x ↦ μx` maps `U_μ(ε)` onto `U₁(με)`. -/
theorem section7_dilB_mem_U_iff (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ t7DilU n hn μ ε ↔ μ • x ∈ t7U n hn (μ * ε) := by
  have ha : μ • ((1 / μ + ε / 2) • t7eN n hn) = (1 + μ * ε / 2) • t7eN n hn := by
    rw [smul_smul]; congr 1; field_simp
  have hb : μ • ((-(1 / μ + ε / 2)) • t7eN n hn) = (-(1 + μ * ε / 2)) • t7eN n hn := by
    rw [smul_smul]; congr 1; field_simp
  have h0 := section7_dilB_mem_ball_iff hμ x 0 5
  rw [smul_zero] at h0
  rw [section7_dilB_U_eq n hn μ ε hμ, section7_dilB_U1_eq n hn (μ * ε), Set.mem_sdiff,
    Set.mem_sdiff, Set.mem_union, Set.mem_union, h0, section7_dilB_mem_closedBall_iff hμ,
    section7_dilB_mem_closedBall_iff hμ, ha, hb]

theorem section7_dilB_isOpen_U1 (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : IsOpen (t7U n hn ε) :=
  (t7Ω n).isOpen.sdiff isClosed_closure

theorem section7_dilB_isOpen_U (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) : IsOpen (t7DilU n hn μ ε) :=
  (t7DilΩ n μ).isOpen.sdiff isClosed_closure

end PaperFormalization.Internal

end
