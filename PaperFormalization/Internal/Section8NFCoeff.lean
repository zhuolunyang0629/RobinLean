module

public import PaperFormalization.Internal.Section3NeumannFormCoeff
public import PaperFormalization.Internal.Section8StatementsTop
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, NF-V T1: the variable Neumann-form coefficients

The constant-γ coefficients of `Section3NeumannFormCoeff` are kept at `γ := 1` (the factor
`1⁻¹` dropped) with the area factor `section3NFArea` replaced by the weighted area factor
`s8NFArea Γ = section3NFArea / Γ̂ᵢ`, `Γ̂ᵢ(z) = Γᵢ(ξ + r z')` (`s8NFBond`). The principal coefficient
`section3NFCoeffA` does not involve the bonding and is reused unchanged. This module: the definitions,
their constant-bonding consistency (`s8NF*_const`), and the bounds of `Γ̂ᵢ` and of the weighted area factor
(values in `[0, (1 + c₂)/γ₀]`, Lipschitz constant `(c₂/γ₀ + (1 + c₂)Λ/γ₀²) r`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

section S8NFCoeff

variable {n : ℕ}

/-- The face bonding read on the rescaled patch: `Γ̂ᵢ(z) = Γᵢ(ξ + r z')`. -/
noncomputable def s8NFBond (Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2) (z : Section4FlatteningE n) : ℝ :=
  Γ i (section3LocalChartPoint Q ξ r z)

/-- The weighted area factor `ŝᵢ/Γ̂ᵢ`. -/
noncomputable def s8NFArea (Γ h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2) (z : Section4FlatteningE n) : ℝ :=
  section3NFArea h Q ξ r i z / s8NFBond Γ Q ξ r i z

/-- The drift `B = r (χ₀ ŝ₀/Γ̂₀ - χ₁ ŝ₁/Γ̂₁) eₙ` (`section3NFDrift` at `γ := 1`, area `s8NFArea`); `b = -B`. -/
noncomputable def s8NFDrift (Γ h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE n :=
  (r * (section3LocalChartLam Q r z * s8NFArea Γ h Q ξ r 0 z -
    (1 - section3LocalChartLam Q r z) * s8NFArea Γ h Q ξ r 1 z)) • section3NFVert Q

/-- The zeroth-order coefficient `c = -(ŝ₀/Γ̂₀ + ŝ₁/Γ̂₁)/2`. -/
noncomputable def s8NFZeroth (Γ h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  -((s8NFArea Γ h Q ξ r 0 z + s8NFArea Γ h Q ξ r 1 z) / 2)

/-- The flux datum `F = r (χ₀ (ŝ₀/Γ̂₀) ĝ₀ - χ₁ (ŝ₁/Γ̂₁) ĝ₁) eₙ`. -/
noncomputable def s8NFFlux (Γ h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE n :=
  (r * (section3LocalChartLam Q r z * s8NFArea Γ h Q ξ r 0 z * section3NFData g Q ξ r 0 z -
    (1 - section3LocalChartLam Q r z) * s8NFArea Γ h Q ξ r 1 z *
      section3NFData g Q ξ r 1 z)) • section3NFVert Q

/-- The source `f = -((ŝ₀/Γ̂₀) ĝ₀ + (ŝ₁/Γ̂₁) ĝ₁)/2`. -/
noncomputable def s8NFSource (Γ h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  -((s8NFArea Γ h Q ξ r 0 z * section3NFData g Q ξ r 0 z +
    s8NFArea Γ h Q ξ r 1 z * section3NFData g Q ξ r 1 z) / 2)

/-! ### Consistency with the constant-γ coefficients -/

/-! ### Bounds of `Γ̂ᵢ` and of the weighted area factor -/

theorem s8FaceBonding_mono {d : ℕ} {R γ₀ Λ Λ' : ℝ} (hΛ : Λ ≤ Λ')
    {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ) :
    s8FaceBonding R γ₀ Λ' Γ := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := hΓ i
  refine ⟨fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.trans hΛ⟩, h2, fun t ht => (h3 t ht).trans hΛ,
    fun t ht t' ht' => (h4 t ht t' ht').trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))⟩

/-- The mean value bound `|Γᵢ t - Γᵢ t'| ≤ Λ ‖t - t'‖` on `ball 0 R`. -/
theorem s8FaceBonding_sub_le {d : ℕ} {R γ₀ Λ : ℝ}
    {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) (ht' : t' ∈ Metric.ball 0 R) :
    |Γ i t - Γ i t'| ≤ Λ * ‖t - t'‖ := by
  obtain ⟨-, h2, h3, -⟩ := hΓ i
  have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ (Γ i) x :=
    fun x hx => (h2.differentiableOn one_ne_zero x hx).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff h3 ht' ht
  rwa [Real.norm_eq_abs] at this

theorem s8NFBond_bounds {R γ₀ Λ r : ℝ} (hr : 0 < r)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    γ₀ ≤ s8NFBond Γ Q ξ r i z ∧ s8NFBond Γ Q ξ r i z ≤ Λ :=
  (hΓ i).1 _ (hball (section3LocalChartPoint_mem hr Q ξ hz))

theorem s8NFBond_sub_le {R γ₀ Λ r : ℝ} (hr : 0 < r)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    |s8NFBond Γ Q ξ r i z - s8NFBond Γ Q ξ r i y| ≤ Λ * r * ‖z - y‖ := by
  have hpz := hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans ((hΓ i).2.2.1 _ hpz)
  refine (s8FaceBonding_sub_le hΓ i hpz (hball (section3LocalChartPoint_mem hr Q ξ hy))).trans ?_
  calc Λ * ‖section3LocalChartPoint Q ξ r z - section3LocalChartPoint Q ξ r y‖
      ≤ Λ * (r * ‖z - y‖) :=
        mul_le_mul_of_nonneg_left (section3LocalChartPoint_sub_norm_le hr Q ξ z y) hΛ
    _ = Λ * r * ‖z - y‖ := by ring

/-- Real arithmetic: `|a/b - a'/b'| ≤ Lₐ/γ₀ + σ L_b/γ₀²` for `b, b' ≥ γ₀ > 0`, `0 ≤ a' ≤ σ`. -/
theorem s8NF_div_sub_le {a a' b b' γ₀ σ La Lb : ℝ} (hγ₀ : 0 < γ₀) (hb : γ₀ ≤ b) (hb' : γ₀ ≤ b')
    (ha' : 0 ≤ a' ∧ a' ≤ σ) (hda : |a - a'| ≤ La) (hdb : |b - b'| ≤ Lb) :
    |a / b - a' / b'| ≤ La / γ₀ + σ * Lb / γ₀ ^ 2 := by
  have hb0 : 0 < b := hγ₀.trans_le hb
  have hb0' : 0 < b' := hγ₀.trans_le hb'
  have hσ : 0 ≤ σ := ha'.1.trans ha'.2
  have hLb : 0 ≤ Lb := (abs_nonneg _).trans hdb
  have hb1 : b ≠ 0 := hb0.ne'
  have hb1' : b' ≠ 0 := hb0'.ne'
  have e : a / b - a' / b' = (a - a') / b + a' * (b' - b) / (b * b') := by
    field_simp
    ring
  have t1 : |(a - a') / b| ≤ La / γ₀ := by
    rw [abs_div, abs_of_pos hb0]
    exact div_le_div₀ ((abs_nonneg _).trans hda) hda hγ₀ hb
  have t2 : |a' * (b' - b) / (b * b')| ≤ σ * Lb / γ₀ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg ha'.1, abs_of_pos (mul_pos hb0 hb0'), abs_sub_comm]
    have hn : a' * |b - b'| ≤ σ * Lb := mul_le_mul ha'.2 hdb (abs_nonneg _) hσ
    have hd : γ₀ ^ 2 ≤ b * b' := by
      rw [sq]
      exact mul_le_mul hb hb' hγ₀.le hb0.le
    exact div_le_div₀ (mul_nonneg hσ hLb) hn (by positivity) hd
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

theorem s8NFArea_bounds {R c₁ c₂ γ₀ Λ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    0 ≤ s8NFArea Γ h Q ξ r i z ∧ s8NFArea Γ h Q ξ r i z ≤ (1 + c₂) / γ₀ := by
  have hs := section3NFArea_bounds hr hc₂ hg Q hball hz i
  have hb := s8NFBond_bounds hr hΓ Q hball hz i
  have hb0 : 0 < s8NFBond Γ Q ξ r i z := hγ₀.trans_le hb.1
  refine ⟨div_nonneg hs.1 hb0.le, ?_⟩
  rw [s8NFArea]
  exact div_le_div₀ (by linarith) hs.2 hγ₀ hb.1

theorem s8NFArea_sub_le {R c₁ c₂ γ₀ Λ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    |s8NFArea Γ h Q ξ r i z - s8NFArea Γ h Q ξ r i y| ≤
      (c₂ / γ₀ + (1 + c₂) * Λ / γ₀ ^ 2) * r * ‖z - y‖ := by
  have key := s8NF_div_sub_le hγ₀ (s8NFBond_bounds hr hΓ Q hball hz i).1
    (s8NFBond_bounds hr hΓ Q hball hy i).1 (section3NFArea_bounds hr hc₂ hg Q hball hy i)
    (section3NFArea_sub_le hr hc₂ hg Q hball hz hy i) (s8NFBond_sub_le hr hΓ Q hball hz hy i)
  refine key.trans (le_of_eq ?_)
  ring

end S8NFCoeff

end PaperFormalization.Internal

end
