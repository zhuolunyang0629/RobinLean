module

public import PaperFormalization.Internal.Section5UHSymThinDefs
public import PaperFormalization.Internal.Section5UHSymThinIncl
public import PaperFormalization.Internal.Section5UHSymThinConfig
public import PaperFormalization.Internal.Section5UHThinSymmetric
public import PaperFormalization.Internal.Section5UHGapHolder
public import Mathlib.Tactic.Positivity

/-! # Lemma 5.5, symmetric thin step from the symmetric thin plus-phase estimate

`section5_uh_symthin_of_nodes (hA4s : thin_plus_phase_symmetric_statement) : section5_uh_symmetric_thin_statement`
and `section5_uh_symmetric_thin` (with `section5_thin_plus_phase_symmetric`). Constants: the symmetric thin plus-phase
estimate at `θ = σ` gives `CA, κ, β₁` before `γ` and `βγ ≤ β₁` after `γ` (`βγ = β₁` for
`n ≥ 3`, `κ ≤ γ βγ`); the inclusion Hölder estimate at `σ` gives `CI`; the weighted-gradient Hölder bound gives `C10` (uniform in the exponent); `Dm ≥ 1` bounds
`diam Ω`. Threshold `η = min (R₀/4) (R₀²/16)`, `C = 1 + Dm · C10 · CA · (1 + CI/k₀ · (2 + M₀ + M₁))`.
`3 ≤ n`: `β₀ = β₁`. `n = 2`: given `Γ`, `β₀ = min β₁ (κ/Γ) ≤ κ/γ ≤ βγ` for `γ ∈ [γ₀, Γ]`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_symthin_ge3 (hN6 : thick_gap_plus_phase_statement)
    (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hA : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ β₁ : ℝ≥0, 0 < β₁ ∧ β₁ ≤ σ ∧ β₁ ≤ σ ∧
      ∀ (γ : ℝ), 0 < γ → γ₀ ≤ γ →
      ∃ β : ℝ≥0, 0 < β ∧ β ≤ β₁ ∧ (3 ≤ n → β = β₁) ∧ κ ≤ γ * (β : ℝ) ∧
        section5_uh_symthin_a4s_body n hn R₀ c₁ σ σ M μ hμ hR₀ hσ hσ_lt C γ β)
    (hI : ∃ CI : ℝ, 0 < CI ∧ section5_uh_symthin_incl_prop n hn σ B Ω hΩ_bounded hΩ_lipschitz γ₀ CI)
    (h10 : ∃ C : ℝ, 0 < C ∧ section5_uh_symthin_b10_prop n R₀ c₁ (1 + M 0 + M 1) C)
    (hDm : ∃ Dm : ℝ, 1 ≤ Dm ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - y‖ ≤ Dm) (hn3 : 3 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ ∃ β₀ : ℝ≥0, 0 < β₀ ∧ β₀ ≤ σ ∧
    ∀ β : ℝ≥0, 0 < β → β ≤ β₀ → ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
      section5_uh_symthin_body n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ M B Ω hΩ_bounded hΩ_lipschitz η β C γ hγ := by
  obtain ⟨CA, κ, hCA, -, β₁, hβ₁, hβ₁σ, -, hγA⟩ := hA
  obtain ⟨CI, hCI, hinc⟩ := hI
  obtain ⟨C10, hC10, hB10⟩ := h10
  obtain ⟨Dm, hDm1, hDm⟩ := hDm
  have hR4 : 0 < R₀ / 4 := by positivity
  have hR16 : 0 < R₀ ^ 2 / 16 := by positivity
  have hC : 0 < 1 + Dm * (C10 * (CA * (1 + CI / k₀ * (2 + M 0 + M 1)))) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (zero_le_one.trans hDm1) (mul_nonneg hC10.le
      (mul_nonneg hCA.le (add_nonneg zero_le_one (mul_nonneg (div_nonneg hCI.le hk₀.le)
        (add_nonneg (add_nonneg zero_le_two (hM 0)) (hM 1)))))))
  refine ⟨min (R₀ / 4) (R₀ ^ 2 / 16), lt_min hR4 hR16, β₁, hβ₁, hβ₁σ, fun β _ hββ₁ => ⟨_, hC, ?_⟩⟩
  intro γ hγ hγγ₀
  have hγA' := hγA γ hγ hγγ₀
  exact section5_uh_symthin_config hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
      hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ CI hCI hinc C10 hC10 hB10 Dm hDm1 hDm CA hCA γ hγ hγγ₀
    hγA'.choose hγA'.choose_spec.1 (hγA'.choose_spec.2.1.trans hβ₁σ) hγA'.choose_spec.2.2.2.2 _
    (min_le_left _ _) (min_le_right _ _) β (hββ₁.trans (hγA'.choose_spec.2.2.1 hn3).ge)

theorem section5_uh_symthin_two (hN6 : thick_gap_plus_phase_statement)
    (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hA : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ β₁ : ℝ≥0, 0 < β₁ ∧ β₁ ≤ σ ∧ β₁ ≤ σ ∧
      ∀ (γ : ℝ), 0 < γ → γ₀ ≤ γ →
      ∃ β : ℝ≥0, 0 < β ∧ β ≤ β₁ ∧ (3 ≤ n → β = β₁) ∧ κ ≤ γ * (β : ℝ) ∧
        section5_uh_symthin_a4s_body n hn R₀ c₁ σ σ M μ hμ hR₀ hσ hσ_lt C γ β)
    (hI : ∃ CI : ℝ, 0 < CI ∧ section5_uh_symthin_incl_prop n hn σ B Ω hΩ_bounded hΩ_lipschitz γ₀ CI)
    (h10 : ∃ C : ℝ, 0 < C ∧ section5_uh_symthin_b10_prop n R₀ c₁ (1 + M 0 + M 1) C)
    (hDm : ∃ Dm : ℝ, 1 ≤ Dm ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - y‖ ≤ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Γ : ℝ), γ₀ ≤ Γ →
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ β₀ ≤ σ ∧ ∀ β : ℝ≥0, 0 < β → β ≤ β₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ → γ ≤ Γ →
      section5_uh_symthin_body n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ M B Ω hΩ_bounded hΩ_lipschitz η β C γ hγ := by
  obtain ⟨CA, κ, hCA, hκ, β₁, hβ₁, hβ₁σ, -, hγA⟩ := hA
  obtain ⟨CI, hCI, hinc⟩ := hI
  obtain ⟨C10, hC10, hB10⟩ := h10
  obtain ⟨Dm, hDm1, hDm⟩ := hDm
  have hR4 : 0 < R₀ / 4 := by positivity
  have hR16 : 0 < R₀ ^ 2 / 16 := by positivity
  have hC : 0 < 1 + Dm * (C10 * (CA * (1 + CI / k₀ * (2 + M 0 + M 1)))) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (zero_le_one.trans hDm1) (mul_nonneg hC10.le
      (mul_nonneg hCA.le (add_nonneg zero_le_one (mul_nonneg (div_nonneg hCI.le hk₀.le)
        (add_nonneg (add_nonneg zero_le_two (hM 0)) (hM 1)))))))
  refine ⟨min (R₀ / 4) (R₀ ^ 2 / 16), lt_min hR4 hR16, fun Γ hΓ => ?_⟩
  have hΓ0 : 0 < Γ := hγ₀.trans_le hΓ
  have hκΓ : 0 ≤ κ / Γ := (div_pos hκ hΓ0).le
  refine ⟨min β₁ ⟨κ / Γ, hκΓ⟩, lt_min hβ₁ (NNReal.coe_pos.1 (div_pos hκ hΓ0)), (min_le_left _ _).trans hβ₁σ,
    fun β _ hββ₀ => ⟨_, hC, ?_⟩⟩
  intro γ hγ hγγ₀ hγΓ
  have hγA' := hγA γ hγ hγγ₀
  have hββγ : β ≤ hγA'.choose := by
    have h1 : (β : ℝ) ≤ κ / Γ := NNReal.coe_le_coe.2 (hββ₀.trans (min_le_right _ _))
    have h2 : κ / Γ ≤ κ / γ := div_le_div_of_nonneg_left hκ.le hγ hγΓ
    have h3 : κ / γ ≤ (hγA'.choose : ℝ) := by
      rw [div_le_iff₀ hγ, mul_comm]
      exact hγA'.choose_spec.2.2.2.1
    exact NNReal.coe_le_coe.1 (h1.trans (h2.trans h3))
  exact section5_uh_symthin_config hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω
      hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ CI hCI hinc C10 hC10 hB10 Dm hDm1 hDm CA hCA γ hγ hγγ₀
    hγA'.choose hγA'.choose_spec.1 (hγA'.choose_spec.2.1.trans hβ₁σ) hγA'.choose_spec.2.2.2.2 _
    (min_le_left _ _) (min_le_right _ _) β hββγ

/-- Lemma 5.5, symmetric clauses, thin-gap step, from the symmetric thin plus-phase estimate. -/
theorem section5_uh_symthin_of_nodes (hA4s : thin_plus_phase_symmetric_statement) :
    section5_uh_symmetric_thin_statement := by
  intro h51 hS3 hTi _hTl hN6 _hNeu n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded
    hB_domain hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀
  have hc₂s : 0 < 1 + M 0 + M 1 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (hM 0)) (hM 1)
  have hA := hA4s h51 hS3 n hn γ₀ μ R₀ c₁ σ σ M hμ hR₀ hσ hσ_lt hγ₀ hc₁ hσ hσ_lt hM
  have hI := section5_uh_symthin_inclusion_rep hTi n hn σ σ hσ le_rfl hσ_lt γ₀ hγ₀ B hB_domain hB_c2σ Ω
    hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  have h10 := section5_gap_holder_of_weighted_gradient n R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂s
  have hDm := section5_uh_symthin_diam hΩ_bounded
  exact ⟨fun hn3 => section5_uh_symthin_ge3 hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded
      hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hA hI h10 hDm hn3,
    fun _ => section5_uh_symthin_two hN6 n hn σ hσ hσ_lt μ R₀ k₀ c₁ hμ hR₀ hk₀ hc₁ M hM B hB_bounded hB_domain hB_c2σ Ω hΩ_bounded
      hΩ_domain hΩ_c11 hΩ_lipschitz γ₀ hγ₀ hA hI h10 hDm⟩

/-- Lemma 5.5, symmetric clauses, thin-gap step (unconditional). -/
theorem section5_uh_symmetric_thin : section5_uh_symmetric_thin_statement :=
  section5_uh_symthin_of_nodes section5_thin_plus_phase_symmetric

end PaperFormalization.Internal

end
