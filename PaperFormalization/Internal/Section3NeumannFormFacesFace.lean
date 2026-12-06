module

public import PaperFormalization.Internal.Section3NeumannFormIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import PaperFormalization.Internal.Section3NeumannFormFacesGeom
public import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form, face step: one Robin face integral as `r^(n-1)` times a rescaled
integral over the unit-scale ball. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- The rescaled face integrand `(τᵢ − gᵢ)(ξ + r z') ζ(z', ±r) sᵢ(ξ + r z')`. -/
noncomputable def section3NFFaceTerm (h g τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (ζ : Section4FlatteningE n → ℝ) (i : Fin 2)
    (z' : Section4FlatteningE (n - 1)) : ℝ :=
  (τ i (ξ + r • z') - g i (ξ + r • z')) *
    ζ (Q.symm (WithLp.toLp 2 (z', if i = 0 then r else -r))) *
    Real.sqrt (1 + ‖fderiv ℝ (h i) (ξ + r • z')‖ ^ 2)

theorem section3NF_area_le {R c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (i : Fin 2) {t : Section4FlatteningE (n - 1)} (ht : t ∈ Metric.ball 0 R) :
    Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) ≤ 1 + c₂ := by
  have hD := section3_graph_deriv_norm_le hg hc₂ i ht
  have h0 := norm_nonneg (fderiv ℝ (h i) t)
  calc Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)
        ≤ Real.sqrt ((1 + c₂) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + c₂ := Real.sqrt_sq (by linarith)

theorem section3NF_zeta_vanish
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ζ : Section4FlatteningE n → ℝ} (hζs : tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2})
    {z' : Section4FlatteningE (n - 1)} (hz' : ¬ ‖z'‖ < 2) (s : ℝ) :
    ζ (Q.symm (WithLp.toLp 2 (z', s))) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hζs hmem
  simp only [mem_setOf_eq, LinearIsometryEquiv.apply_symm_apply] at this
  exact hz' this

/-- Face side: one Robin face integral as `r^(n-1)` times a rescaled integral over `B₂`. -/
theorem section3NF_face_side {R c₁ c₂ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (g : Fin 2 → Section4FlatteningE (n - 1) → ℝ) (Sg : Fin 2 → ℝ)
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    (hgb : ∀ i, ∀ t ∈ Metric.ball 0 R, |g i t| ≤ Sg i)
    {ζ : Section4FlatteningE n → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2})
    (ψ : Section4FlatteningE n → ℝ) (hψ : ∀ x, ψ x =
      if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0)
    (τ0 : Section4FlatteningE n → ℝ) (τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (μ : Measure (Section4FlatteningE n)) (i : Fin 2)
    (hface : ∀ f : Section4FlatteningE n → ℝ, (∫ x, f x ∂μ) =
      ∫ t in Metric.ball 0 R, f (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
    (hτ0 : ∀ t, τ0 (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = τ i t)
    (hτ : MemLp (τ i) 2 (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R))) :
    (∫ x, (τ0 x - g i (Q (x - a)).fst) * ψ x ∂μ) =
        r ^ (n - 1) * ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ i z' ∧
      Integrable (section3NFFaceTerm h g τ Q ξ r ζ i)
        (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2)) := by
  let σ : ℝ := if i = 0 then r else -r
  let G : Section4FlatteningE (n - 1) → ℝ := fun t =>
    (τ i t - g i t) * ζ (Q.symm (WithLp.toLp 2 (r⁻¹ • (t - ξ), σ))) *
      Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)
  have hout : ∀ t, t ∉ Metric.ball (0 : Section4FlatteningE (n - 1)) R → G t = 0 := by
    intro t ht
    have hz : ¬ ‖r⁻¹ • (t - ξ)‖ < 2 := by
      intro hlt
      apply ht
      apply hball
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)] at hlt
      rw [Metric.mem_ball, dist_eq_norm]
      have := (inv_mul_lt_iff₀ hr).1 hlt
      linarith
    simp only [G, section3NF_zeta_vanish Q hζs hz, mul_zero, zero_mul]
  -- step 1–2: parametrize and identify the test function
  have h12 : (∫ x, (τ0 x - g i (Q (x - a)).fst) * ψ x ∂μ) =
      ∫ t in Metric.ball 0 R, G t := by
    rw [hface]
    refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
    simp only [G, σ, hψ, hτ0, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
      WithLp.toLp_fst]
    rw [if_pos (mem_ball_zero_iff.1 ht), section3NF_chartInv_face hε hr hg hc₁ a Q ξ i ht]
  -- step 3: extend to the whole space
  have h3 : (∫ t in Metric.ball 0 R, G t) = ∫ t, G t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  -- step 4: rescale
  have hfin : Module.finrank ℝ (Section4FlatteningE (n - 1)) = n - 1 := finrank_euclideanSpace_fin
  have h4 : (∫ z', G (ξ + r • z')) = (r ^ (n - 1))⁻¹ * ∫ t, G t := by
    have e1 := Measure.integral_comp_smul (volume : Measure (Section4FlatteningE (n - 1)))
      (fun y => G (ξ + y)) r
    rw [integral_add_left_eq_self, hfin, abs_of_pos (inv_pos.2 (pow_pos hr _)),
      smul_eq_mul] at e1
    exact e1
  have hGF : ∀ z', G (ξ + r • z') = section3NFFaceTerm h g τ Q ξ r ζ i z' := by
    intro z'
    simp only [G, section3NFFaceTerm, σ, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  have hFout : ∀ z', z' ∉ Metric.ball (0 : Section4FlatteningE (n - 1)) 2 →
      section3NFFaceTerm h g τ Q ξ r ζ i z' = 0 := by
    intro z' hz'
    rw [mem_ball_zero_iff] at hz'
    simp only [section3NFFaceTerm, section3NF_zeta_vanish Q hζs hz', mul_zero, zero_mul]
  have h5 : (∫ z', G (ξ + r • z')) = ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ i z' := by
    simp only [hGF]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hFout).symm
  -- integrability
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨Cζ, hCζ⟩ := hζ.bounded_above_of_compact_support hζc
  have hτi : Integrable (τ i) (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R)) :=
    hτ.integrable (by norm_num)
  have hgi : Integrable (g i) (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R)) :=
    (integrable_const (Sg i)).mono' ((hgc i).aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]; exact hgb i t ht))
  have hderiv : ContinuousOn (fderiv ℝ (h i)) (Metric.ball 0 R) :=
    (hg.1 i).2.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hbdd : ContinuousOn (fun t => ζ (Q.symm (WithLp.toLp 2 (r⁻¹ • (t - ξ), σ))) *
      Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) (Metric.ball 0 R) := by
    apply ContinuousOn.mul
    · exact (hζ.comp (by fun_prop)).continuousOn
    · exact (continuousOn_const.add (hderiv.norm.pow 2)).sqrt
  have hGR : Integrable G (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R)) := by
    have hbound : ∀ t ∈ Metric.ball (0 : Section4FlatteningE (n - 1)) R,
        ‖ζ (Q.symm (WithLp.toLp 2 (r⁻¹ • (t - ξ), σ))) *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)‖ ≤ Cζ * (1 + c₂) := by
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (hCζ _) (section3NF_area_le hc₂ hg i ht) (Real.sqrt_nonneg _)
        ((norm_nonneg _).trans (hCζ 0))
    have := (hτi.sub hgi).mul_bdd (c := Cζ * (1 + c₂))
      (hbdd.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hbound))
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [G, Pi.sub_apply]
    ring
  have hG : Integrable G := by
    have hGR' : IntegrableOn G (Metric.ball 0 R) := hGR
    rw [← integrable_indicator_iff measurableSet_ball] at hGR'
    refine hGR'.congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Metric.ball (0 : Section4FlatteningE (n - 1)) R
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, hout t ht]
  have hF : Integrable (section3NFFaceTerm h g τ Q ξ r ζ i) := by
    have := (hG.comp_add_left ξ).comp_smul hr.ne'
    refine this.congr (Filter.Eventually.of_forall fun z' => ?_)
    exact hGF z'
  refine ⟨?_, hF.restrict⟩
  rw [h12, h3, ← h5, h4, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr _).ne', one_mul]

end PaperFormalization.Internal
