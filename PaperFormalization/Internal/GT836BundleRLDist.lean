module

public import PaperFormalization.Internal.GT836BundleRLNorm
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.WeakGradientLinear
public import PaperFormalization.Internal.H1SmoothDensity

/-! # Cutoff approximation distance estimate -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal.GT836Bundle

theorem rl_rep {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ' : ℝ) (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ1 : ∀ x ∈ Metric.closedBall x₀ ρ', ∀ᶠ y in nhds x, χ y = 1)
    (v : ↥(Sobolev.h1_subspace U))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0) :
    (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      χ x * (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x = (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) ∧
    (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      χ x • (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x +
        (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x • gradient χ x =
      (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) := by
  have hmeas : MeasurableSet ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ') :=
    U.isOpen.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  let W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ',
      U.isOpen.sdiff Metric.isClosed_closedBall⟩
  have hW'U : W' ≤ U := Set.sdiff_subset
  have hv2 : (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')]
      (fun _ => 0) := by
    have h1 := has_weak_gradient_on_mono v.property hW'U
    have h2 : Sobolev.has_weak_gradient_on W' (fun _ => (0 : ℝ)) v.val.snd :=
      (has_weak_gradient_on_congr_ae hv Filter.EventuallyEq.rfl).mp h1
    exact ae_eq_of_has_weak_gradient_on h2 has_weak_gradient_on_zero
  have hout : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ Metric.closedBall x₀ ρ' → (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 ∧
        (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
    have a1 := (ae_restrict_iff' hmeas).mp hv
    have a2 := (ae_restrict_iff' hmeas).mp hv2
    filter_upwards [ae_restrict_of_ae a1, ae_restrict_of_ae a2,
      ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hxU hxc
    exact ⟨h1 ⟨hxU, hxc⟩, h2 ⟨hxU, hxc⟩⟩
  constructor
  · filter_upwards [hout] with x hx
    by_cases hxc : x ∈ Metric.closedBall x₀ ρ'
    · rw [(hχ1 x hxc).self_of_nhds, one_mul]
    · rw [(hx hxc).1, mul_zero]
  · filter_upwards [hout] with x hx
    by_cases hxc : x ∈ Metric.closedBall x₀ ρ'
    · rw [(hχ1 x hxc).self_of_nhds, rl_gradient_eventually_one (hχ1 x hxc), one_smul, smul_zero, add_zero]
    · rw [(hx hxc).1, (hx hxc).2, smul_zero, zero_smul, add_zero]

theorem rl_dist {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, ‖gradient χ x‖ ≤ B)
    (v w w' : ↥(Sobolev.h1_subspace U)) (ψ ψ' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψ'eq : ψ' = fun x => ψ x * χ x)
    (hw1 : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] ψ)
    (hw2 : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] gradient ψ)
    (hw'1 : (w'.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] ψ')
    (hw'2 : (w'.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] gradient ψ')
    (hrep1 : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      χ x * (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x = (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hrep2 : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      χ x • (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x +
        (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x • gradient χ x =
      (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) :
    dist v w' ≤ (2 + B) * dist v w := by
  have hgr : ∀ x, gradient ψ' x = ψ x • gradient χ x + χ x • gradient ψ x := by
    intro x
    rw [hψ'eq]
    exact rl_gradient_mul ψ χ hψ hχ x
  have hχabs : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  have hb1 : ‖v.val.fst - w'.val.fst‖ ≤ 1 * ‖v.val.fst - w.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub v.val.fst w'.val.fst, Lp.coeFn_sub v.val.fst w.val.fst,
      hw1, hw'1, hrep1] with x h1 h2 h3 h4 h5
    have e1 : ((v.val.fst - w'.val.fst : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ) x =
        χ x * ((v.val.fst - w.val.fst : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      simp only [Pi.sub_apply] at h1 h2
      rw [h1, h2, h3, h4, hψ'eq]
      linear_combination (-1 : ℝ) * h5
    rw [e1, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hχabs x) (norm_nonneg _)
  have hb2 : ‖v.val.snd - w'.val.snd‖ ≤ ‖v.val.snd - w.val.snd‖ + B * ‖v.val.fst - w.val.fst‖ := by
    apply rl_snd_norm_le (v.val.fst - w.val.fst) (v.val.snd - w.val.snd) _ χ hχ hχabs B hB
    filter_upwards [Lp.coeFn_sub v.val.snd w'.val.snd, Lp.coeFn_sub v.val.snd w.val.snd,
      Lp.coeFn_sub v.val.fst w.val.fst, hw2, hw'2, hw1, hrep2] with x h1 h2 h3 h4 h5 h6 h7
    simp only [Pi.sub_apply] at h1 h2 h3
    simp only [h1, h2, h3, h4, h5, h6, hgr]
    exact rl_vec _ _ _ _ _ _ h7
  have hdd : dist v w' ^ 2 = ‖v.val.fst - w'.val.fst‖ ^ 2 + ‖v.val.snd - w'.val.snd‖ ^ 2 := by
    rw [dist_sq_h1_subspace_components]; simp only [dist_eq_norm]
  have hde : dist v w ^ 2 = ‖v.val.fst - w.val.fst‖ ^ 2 + ‖v.val.snd - w.val.snd‖ ^ 2 := by
    rw [dist_sq_h1_subspace_components]; simp only [dist_eq_norm]
  have hn := rl_aux1 _ _ _ dist_nonneg (norm_nonneg _) (norm_nonneg _) hde
  have hD := rl_aux2 _ _ _ dist_nonneg (norm_nonneg _) (norm_nonneg _) hdd
  have hn1 := hn.1
  have hn2 := hn.2
  linarith [mul_le_mul_of_nonneg_left hn1 hB0]

end PaperFormalization.Internal.GT836Bundle
