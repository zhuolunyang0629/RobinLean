module

public import PaperFormalization.Internal.Section5LinftyBoundHardy
public import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Internal.Section5ReducedUniqueness
import PaperFormalization.Internal.SmoothH1Norm

/-! # The Hardy estimate on the frozen H1 zero-boundary unit ball -/

set_option autoImplicit false

public section
open MeasureTheory
open scoped ContDiff
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

private theorem section5_linfty_lp_scalar_norm_sq
    (d : ℕ) (m : Measure (E d)) (f : Lp ℝ 2 m) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private theorem section5_linfty_lp_weighted_norm_sq
    (d : ℕ) (m : Measure (E d))
    (T : Lp (E d) 2 m →L[ℝ] Lp (E d) 2 m)
    (hT : ∀ f, (T f : E d → E d) =ᵐ[m] fun x => ‖x‖ • f x)
    (g : Lp (E d) 2 m) :
    ‖T g‖ ^ 2 = ∫ x, ‖x‖ ^ 2 * ‖g x‖ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hT g] with x hx
  rw [real_inner_self_eq_norm_sq, hx, norm_smul, Real.norm_of_nonneg (norm_nonneg x), mul_pow]

/-- The nonsingular Hardy estimate on the actual frozen H¹₀ unit ball. -/
theorem section5_linfty_h10_hardy
    (d : ℕ) (hd : 1 ≤ d)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (hu : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u) :
    (∫ x, u.val.fst x ^ 2 ∂volume.restrict (Metric.ball 0 1)) ≤
      4 * ∫ x, ‖x‖ ^ 2 * ‖u.val.snd x‖ ^ 2 ∂volume.restrict (Metric.ball 0 1) := by
  let B : O d := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let H := ↥(Sobolev.h1_subspace B)
  let P : H →L[ℝ] Lp ℝ 2 m :=
    (WithLp.fstL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  let D : H →L[ℝ] Lp (E d) 2 m :=
    (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  have hb : ∀ᵐ x ∂m, |‖x‖| ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hx1 : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    simpa only [abs_norm] using hx1.le
  exact (section5_exists_bounded_multiplier (fun x : E d => ‖x‖)
    measurable_norm.aestronglyMeasurable 1 hb).elim fun T hT => by
    have hP (z : H) : ‖P z‖ ^ 2 = ∫ x, z.val.fst x ^ 2 ∂m := by
      change ‖z.val.fst‖ ^ 2 = _
      exact section5_linfty_lp_scalar_norm_sq d _ z.val.fst
    have hD (z : H) : ‖T (D z)‖ ^ 2 = ∫ x, ‖x‖ ^ 2 * ‖z.val.snd x‖ ^ 2 ∂m := by
      exact section5_linfty_lp_weighted_norm_sq d m T hT (D z)
    let S : Set H := {z | ∃ ψ : E d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ (B : Set (E d)) ∧ ψ =ᵐ[m] z.val.fst}
    have htest : S ⊆ {z | ‖P z‖ ^ 2 ≤ 4 * ‖T (D z)‖ ^ 2} := by
      intro z hz
      change ‖P z‖ ^ 2 ≤ 4 * ‖T (D z)‖ ^ 2
      exact hz.elim fun ψ hψ => by
        have hgrad := ae_eq_gradient_of_h1_representative_of_contDiff z
          (hψ.1.of_le (by simp)) hψ.2.2.2.symm
        have hsubgrad : tsupport (gradient ψ) ⊆ tsupport ψ :=
          (tsupport_comp_subset
            (map_zero (InnerProductSpace.toDual ℝ (E d)).symm) (fderiv ℝ ψ)).trans
            (tsupport_fderiv_subset ℝ)
        have hs : (∫ x, ψ x ^ 2 ∂m) = ∫ x, ψ x ^ 2 := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hxψ : x ∉ tsupport ψ := fun h => hx (hψ.2.2.1 h)
          rw [image_eq_zero_of_notMem_tsupport hxψ, zero_pow (by decide : 2 ≠ 0)]
        have hg : (∫ x, ‖x‖ ^ 2 * ‖gradient ψ x‖ ^ 2 ∂m) =
            ∫ x, ‖x‖ ^ 2 * ‖gradient ψ x‖ ^ 2 := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hxg : x ∉ tsupport (gradient ψ) := fun h => hx (hψ.2.2.1 (hsubgrad h))
          rw [image_eq_zero_of_notMem_tsupport hxg, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        have hhardy := section5_linfty_smooth_hardy d hd ψ (hψ.1.of_le (by simp)) hψ.2.1
        rw [← hs, ← hg] at hhardy
        rw [hP, hD]
        have hscalar : (∫ x, z.val.fst x ^ 2 ∂m) = ∫ x, ψ x ^ 2 ∂m :=
          integral_congr_ae (hψ.2.2.2.symm.fun_comp (fun r : ℝ => r ^ 2))
        have hvector : (∫ x, ‖x‖ ^ 2 * ‖z.val.snd x‖ ^ 2 ∂m) =
            ∫ x, ‖x‖ ^ 2 * ‖gradient ψ x‖ ^ 2 ∂m := by
          apply integral_congr_ae
          filter_upwards [hgrad] with x hx
          rw [hx]
        rw [hscalar, hvector]
        exact hhardy
    have hclosed : IsClosed {z : H | ‖P z‖ ^ 2 ≤ 4 * ‖T (D z)‖ ^ 2} :=
      isClosed_le (P.continuous.norm.pow 2)
        (continuous_const.mul ((T.comp D).continuous.norm.pow 2))
    have hmem : ‖P u‖ ^ 2 ≤ 4 * ‖T (D u)‖ ^ 2 := (closure_minimal htest hclosed) hu
    rwa [hP, hD] at hmem

end PaperFormalization.Internal

end
