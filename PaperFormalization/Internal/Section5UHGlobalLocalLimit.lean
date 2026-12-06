module

public import PaperFormalization.Internal.Section5UHGlobalLocalCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Removing the lateral wall cutoff

Dominated convergence for the bulk and face terms of the cut-off local Robin identity.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff

namespace PaperFormalization.Internal

section Limit

open MeasureTheory

variable {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
  (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))

/-- Face terms: the cut-off integrals converge by dominated convergence. -/
theorem section5UH_wall_cutoff_face_tendsto (R : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable (fun x => f x * ψ x) μ)
    (hR : ∀ᵐ x ∂μ, ‖(Q (x - a)).fst‖ < R) :
    Tendsto (fun k : ℕ => ∫ x, f x * (section5UHWallCutoff a Q R k x * ψ x) ∂μ) atTop
      (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * ψ x‖) (fun k => ?_) hf.norm
    (fun k => ?_) ?_
  · have hc := (section5UHWallCutoff_contDiff a Q R k).continuous.aestronglyMeasurable (μ := μ)
    refine (hf.aestronglyMeasurable.mul hc).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  · refine Eventually.of_forall fun x => ?_
    have h01 := section5UHWallCutoff_mem_Icc a Q R k x
    rw [show f x * (section5UHWallCutoff a Q R k x * ψ x) =
      section5UHWallCutoff a Q R k x * (f x * ψ x) by ring, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg h01.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h01.2
  · filter_upwards [hR] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [section5UHWallCutoff_eventually a Q hx] with k hk
    rw [hk.1, one_mul]

/-- Pairing a continuous derivative field, bounded on a bounded set, with an integrable field. -/
theorem section5UH_fderiv_apply_integrable {W : Set (EuclideanSpace ℝ (Fin n))}
    (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : Integrable G (volume.restrict W)) :
    Integrable (fun x => fderiv ℝ ψ x (G x)) (volume.restrict W) := by
  have hDψc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C₁, hC₁⟩ := hWb.isCompact_closure.exists_bound_of_continuousOn hDψc.continuousOn
  refine Integrable.mono' (hG.norm.const_mul C₁) ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hDψc.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hWm] with x hx
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC₁ x (subset_closure hx)) (norm_nonneg _))

/-- Bulk term: the cut-off integrals converge, using the linear decay of `ψ` at the wall against
the `k`-uniform weighted gradient bound of the cutoff. -/
theorem section5UH_wall_cutoff_bulk_tendsto {R : ℝ} (hR : 0 < R)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W)
    (hWR : ∀ x ∈ W, ‖(Q (x - a)).fst‖ < R) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hwall : ∀ x, ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : Integrable G (volume.restrict W)) :
    Tendsto (fun k : ℕ => ∫ x in W,
        fderiv ℝ (fun y => section5UHWallCutoff a Q R k y * ψ y) x (G x)) atTop
      (𝓝 (∫ x in W, fderiv ℝ ψ x (G x))) := by
  obtain ⟨C₂, hC₂⟩ := section5UH_wall_decay a Q hR hψ hwall hWb
  obtain ⟨Cχ, hCχ0, hCχ⟩ := section5UHWallCutoff_fderiv_bound a Q hR
  have hDψc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C₁, hC₁⟩ := hWb.isCompact_closure.exists_bound_of_continuousOn hDψc.continuousOn
  set B : ℝ := max C₁ 0 + max C₂ 0 * Cχ with hB
  have hχd : ∀ k, Differentiable ℝ (section5UHWallCutoff a Q R k) := fun k =>
    (section5UHWallCutoff_contDiff a Q R k).differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hder : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y => section5UHWallCutoff a Q R k y * ψ y) x =
        section5UHWallCutoff a Q R k x • fderiv ℝ ψ x +
          ψ x • fderiv ℝ (section5UHWallCutoff a Q R k) x := fun k x =>
    fderiv_mul (hχd k x) (hψd x)
  have hbd : ∀ (k : ℕ), ∀ x ∈ W,
      ‖fderiv ℝ (fun y => section5UHWallCutoff a Q R k y * ψ y) x‖ ≤ B := by
    intro k x hx
    have hxR := hWR x hx
    have hc : 0 ≤ R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2 := by nlinarith [norm_nonneg (Q (x - a)).fst]
    have h01 := section5UHWallCutoff_mem_Icc a Q R k x
    have hψx : |ψ x| ≤ max C₂ 0 * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) :=
      (hC₂ x hx hxR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
    rw [hder]
    calc ‖section5UHWallCutoff a Q R k x • fderiv ℝ ψ x +
          ψ x • fderiv ℝ (section5UHWallCutoff a Q R k) x‖
        ≤ ‖section5UHWallCutoff a Q R k x • fderiv ℝ ψ x‖ +
          ‖ψ x • fderiv ℝ (section5UHWallCutoff a Q R k) x‖ := norm_add_le _ _
      _ = |section5UHWallCutoff a Q R k x| * ‖fderiv ℝ ψ x‖ +
          |ψ x| * ‖fderiv ℝ (section5UHWallCutoff a Q R k) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * max C₁ 0 + (max C₂ 0 * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2)) *
          ‖fderiv ℝ (section5UHWallCutoff a Q R k) x‖ := by
          gcongr
          · rw [abs_of_nonneg h01.1]; exact h01.2
          · exact (hC₁ x (subset_closure hx)).trans (le_max_left _ _)
      _ = max C₁ 0 + max C₂ 0 * ((R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) *
          ‖fderiv ℝ (section5UHWallCutoff a Q R k) x‖) := by ring
      _ ≤ B := by
          rw [hB]
          gcongr
          exact hCχ k x hxR
  refine tendsto_integral_of_dominated_convergence (fun x => B * ‖G x‖) (fun k => ?_)
    (hG.norm.const_mul B) (fun k => ?_) ?_
  · have hc : Continuous (fderiv ℝ (fun y => section5UHWallCutoff a Q R k y * ψ y)) :=
      ((section5UHWallCutoff_contDiff a Q R k).mul hψ).continuous_fderiv (by simp)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hWm] with x hx
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbd k x hx) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem hWm] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [section5UHWallCutoff_eventually a Q (hWR x hx)] with k hk
    rw [hder, hk.1, hk.2, one_smul, smul_zero, add_zero]

/-- Passing to the limit in the cut-off local Robin identities. -/
theorem section5UH_cutoff_identity_limit {R : ℝ} (hR : 0 < R)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W)
    (hWR : ∀ x ∈ W, ‖(Q (x - a)).fst‖ < R) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hwall : ∀ x, ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : Integrable G (volume.restrict W)) (γ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (Γ : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (hΓm : ∀ i, MeasurableSet (Γ i))
    (hΓR : ∀ i, ∀ x ∈ Γ i, ‖(Q (x - a)).fst‖ < R) (f : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i, Integrable (fun x => f i x * ψ x) (μ.restrict (Γ i)))
    (hstep : ∀ m : ℕ, (∫ x in W,
        fderiv ℝ (fun y => section5UHWallCutoff a Q R m y * ψ y) x (G x)) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x in Γ i, f i x * (section5UHWallCutoff a Q R m x * ψ x) ∂μ = 0) :
    (∫ x in W, fderiv ℝ ψ x (G x)) + ∑ i : Fin 2, γ⁻¹ * ∫ x in Γ i, f i x * ψ x ∂μ = 0 := by
  have hbulk := section5UH_wall_cutoff_bulk_tendsto a Q hR hWm hWb hWR hψ hwall hG
  have hface : ∀ i : Fin 2, Tendsto (fun m : ℕ =>
      ∫ x in Γ i, f i x * (section5UHWallCutoff a Q R m x * ψ x) ∂μ) atTop
      (𝓝 (∫ x in Γ i, f i x * ψ x ∂μ)) := by
    intro i
    refine section5UH_wall_cutoff_face_tendsto a Q R (hf i) ?_
    filter_upwards [ae_restrict_mem (hΓm i)] with x hx
    exact hΓR i x hx
  have hlim := hbulk.add (((hface 0).const_mul γ⁻¹).add ((hface 1).const_mul γ⁻¹))
  have hzero : ∀ m : ℕ, (∫ x in W,
      fderiv ℝ (fun y => section5UHWallCutoff a Q R m y * ψ y) x (G x)) +
      (γ⁻¹ * ∫ x in Γ 0, f 0 x * (section5UHWallCutoff a Q R m x * ψ x) ∂μ +
        γ⁻¹ * ∫ x in Γ 1, f 1 x * (section5UHWallCutoff a Q R m x * ψ x) ∂μ) = 0 := by
    intro m
    have := hstep m
    rwa [Fin.sum_univ_two] at this
  rw [Fin.sum_univ_two]
  refine tendsto_nhds_unique hlim ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
  exact (hzero m).symm

end Limit

end PaperFormalization.Internal

end
