module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.GT836AbsorbFlux
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperFormalization.Internal.WeakGradientCompSmooth
import PaperFormalization.Internal.WeakGradientLinear

/-! # V05b: flux absorption (`gt836_absorb_flux_statement`, A23 `AbsorbFlux.candidate`)

The flat flux `∫_T q ψ dσ` is the divergence datum `-q(Px) e_j` on the upper half ball, and
subtracting a `C¹` function `w` leaves the residual field
`F_i = (if i = j then -q(Px) else 0) - ∑_k A_ik ∂_k w`. The weak gradient of `u - w` is
`Du - ∇w` because the classical gradient of a `C¹` function is its weak gradient. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization in
/-- V05b, exactly `gt836_absorb_flux_statement` (A23 `AbsorbFlux.candidate`): the flat flux is the
divergence datum `-q(Px) e_j`, and subtracting a `C¹` function `w` leaves the residual field `F`. -/
theorem gt836_absorb_flux :
  ∀ (n : ℕ) (j : Fin n) (r : ℝ), 0 < r →
  let E := EuclideanSpace ℝ (Fin n)
  let B : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  let T : Set E := {x ∈ (B : Set E) | x j = 0}
  let σ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure E).restrict T
  ∀ W : TopologicalSpace.Opens E,
  (W : Set E) = {x ∈ (B : Set E) | 0 < x j} →
  ∀ (u : E → ℝ) (Du : E → E) (A : Fin n → Fin n → E → ℝ) (q : E → ℝ),
  Sobolev.has_weak_gradient_on W u Du →
  MemLp u 2 (volume.restrict (W : Set E)) →
  MemLp Du 2 (volume.restrict (W : Set E)) →
  (∀ i k, MemLp (A i k) ∞ (volume.restrict (W : Set E))) →
  ContinuousOn q (closure T) →
  (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set E) →
    (∫ x, (∑ i, ∑ k, A i k x * Du x k *
      (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (W : Set E)) =
    ∫ x, q x * ψ x ∂σ) →
  ∀ w : E → ℝ,
  ContDiffOn ℝ 1 w (Metric.ball (0 : E) (2 * r)) →
  let Dv := fun x : E => Du x - gradient w x
  let F := fun i x => (if i = j then -q (P x) else 0) -
    ∑ k, A i k x * (gradient w x) k
  Sobolev.has_weak_gradient_on W (fun x => u x - w x) Dv ∧
  ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set E) →
    (∫ x, (∑ i, ∑ k, A i k x * Dv x k *
      (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (W : Set E)) =
    ∫ x, (∑ i, F i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))
      ∂volume.restrict (W : Set E) := by
  intro n j r hr E B P T σ W hW u Du A q hgrad hu hDu hA hq hflux w hw Dv F
  have hWB : (W : Set E) ⊆ Metric.ball (0 : E) r := by
    rw [hW]
    exact fun x hx => hx.1
  have hWm : MeasurableSet (W : Set E) := W.isOpen.measurableSet
  have hWfin : volume (W : Set E) < ⊤ := (measure_mono hWB).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (W : Set E)) := isFiniteMeasure_restrict.2 hWfin.ne
  have hball : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hwW : ContDiffOn ℝ 1 w (W : Set E) := hw.mono (hWB.trans hball)
  refine ⟨?_, ?_⟩
  · have h1 := has_weak_gradient_on_add hgrad
      (has_weak_gradient_on_smul (-1) (has_weak_gradient_on_gradient_of_contDiffOn W hwW))
    have hf : (fun x => u x + (-1) * w x) = fun x => u x - w x := by
      funext x
      ring
    have hg : (fun x => Du x + (-1 : ℝ) • gradient w x) = Dv := by
      funext x
      simp [Dv, sub_eq_add_neg]
    rw [hf, hg] at h1
    exact h1
  · intro ψ hψ hψc hψB
    have hψB' : tsupport ψ ⊆ Metric.ball (0 : E) r := hψB
    set d : Fin n → E → ℝ := fun i x => (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)) with hd
    have hdcont : ∀ i, Continuous (d i) := fun i =>
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdbound : ∀ i, ∃ C, ∀ x, ‖d i x‖ ≤ C := fun i =>
      (hψc.fderiv_apply (𝕜 := ℝ) (PiLp.single 2 i (1 : ℝ))).exists_bound_of_continuous (hdcont i)
    choose Cd hCd using hdbound
    have hd0 : ∀ i x, x ∉ tsupport ψ → d i x = 0 := by
      intro i x hx
      simp [d, fderiv_of_notMem_tsupport ℝ hx]
    -- the gradient of `w` is bounded on the support of the test
    have hgradcont : ContinuousOn (gradient w) (Metric.ball (0 : E) (2 * r)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hw.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
    obtain ⟨Cg, hCg⟩ := (show IsCompact (tsupport ψ) from hψc).exists_bound_of_continuousOn
      (hgradcont.mono (hψB'.trans hball))
    have hcomp : ∀ k : Fin n, Continuous fun v : E => v k := fun k =>
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    have hgk : ∀ i k, ∀ x, ‖gradient w x k * d i x‖ ≤ max Cg 0 * max (Cd i) 0 := by
      intro i k x
      by_cases hx : x ∈ tsupport ψ
      · rw [norm_mul]
        exact mul_le_mul (((PiLp.norm_apply_le _ k).trans (hCg x hx)).trans (le_max_left _ _))
          ((hCd i x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · rw [hd0 i x hx, mul_zero, norm_zero]
        exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have hgkm : ∀ i k, AEStronglyMeasurable (fun x => gradient w x k * d i x)
        (volume.restrict (W : Set E)) := fun i k =>
      (((hcomp k).comp_continuousOn (hgradcont.mono (hWB.trans hball))).mul
        (hdcont i).continuousOn).aestronglyMeasurable hWm
    -- integrability of the three pieces
    have hDuk : ∀ k, Integrable (fun x => Du x k) (volume.restrict (W : Set E)) := fun k =>
      (hDu.of_le ((hcomp k).comp_aestronglyMeasurable hDu.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le _ k)).integrable one_le_two
    have hX : ∀ i k, Integrable (fun x => A i k x * Du x k * d i x)
        (volume.restrict (W : Set E)) := fun i k =>
      ((hDuk k).mul_of_top_right (hA i k)).mul_bdd (hdcont i).aestronglyMeasurable
        (Filter.Eventually.of_forall (hCd i))
    have hY : ∀ i k, Integrable (fun x => A i k x * gradient w x k * d i x)
        (volume.restrict (W : Set E)) := by
      intro i k
      have h := ((hA i k).integrable le_top).mul_bdd (hgkm i k)
        (Filter.Eventually.of_forall (hgk i k))
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      ring
    have hZ : Integrable (fun x => -q (P x) * d j x) (volume.restrict (W : Set E)) := by
      have h := gt836V05b_datum_integrableOn j hq hψ hψc
      rw [hW]
      exact h
    have hXs : Integrable (fun x => ∑ i, ∑ k, A i k x * Du x k * d i x)
        (volume.restrict (W : Set E)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hX i k
    have hYs : Integrable (fun x => ∑ i, ∑ k, A i k x * gradient w x k * d i x)
        (volume.restrict (W : Set E)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hY i k
    -- the flat flux identity
    have key : (∫ x, q x * ψ x ∂σ) =
        ∫ x in (W : Set E), -q (P x) * d j x := by
      rw [hW]
      exact gt836V05b_flux_identity j hr hq hψ hψc hψB'
    have hL : ∀ x, (∑ i, ∑ k, A i k x * Dv x k * d i x) =
        (∑ i, ∑ k, A i k x * Du x k * d i x) -
          ∑ i, ∑ k, A i k x * gradient w x k * d i x := by
      intro x
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Dv x k = Du x k - gradient w x k := rfl
      rw [hsub]
      ring
    have hR : ∀ x, (∑ i, F i x * d i x) =
        -q (P x) * d j x - ∑ i, ∑ k, A i k x * gradient w x k * d i x := by
      intro x
      simp only [F, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (∫ x, (∑ i, ∑ k, A i k x * Dv x k * d i x) ∂volume.restrict (W : Set E)) =
      ∫ x, (∑ i, F i x * d i x) ∂volume.restrict (W : Set E)
    simp only [hL, hR]
    rw [integral_sub hXs hYs, integral_sub hZ hYs, hflux ψ hψ hψc hψB, key]

end PaperFormalization.Internal

end
