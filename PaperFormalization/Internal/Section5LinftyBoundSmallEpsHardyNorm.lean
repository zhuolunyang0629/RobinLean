module

public import PaperFormalization.Internal.Section5LinftyBoundHardyH10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # I01 HardyNorm -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Hardy in extended L2 norms on the actual H10 unit ball. -/
theorem section5_linfty_i01_h10_hardy_norm
    (d : ℕ) (hd : 1 ≤ d)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (hu : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u) :
    eLpNorm u.val.fst 2 (volume.restrict (Metric.ball 0 1)) ≤
      2 * eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2
        (volume.restrict (Metric.ball 0 1)) := by
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  have hm : MemLp (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m := by
    apply (Lp.memLp u.val.snd).norm.of_le_mul (c := 1)
      (measurable_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).norm)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change ‖‖x‖ * ‖u.val.snd x‖‖ ≤ 1 * ‖‖u.val.snd x‖‖
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _)),
      Real.norm_of_nonneg (norm_nonneg _), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (show ‖x‖ ≤ 1 from
      (show ‖x‖ < 1 by simpa using hx).le)
  have hsq : (eLpNorm u.val.fst 2 m).toReal ^ 2 ≤
      4 * (eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m).toReal ^ 2 := by
    have hp : (eLpNorm u.val.fst 2 m).toReal ^ 2 = ∫ x, u.val.fst x ^ 2 ∂m := by
      have hn : (eLpNorm u.val.fst 2 m).toReal = ‖u.val.fst‖ := by
        simpa only [m, TopologicalSpace.Opens.coe_mk] using (Lp.norm_def u.val.fst).symm
      rw [hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Real.inner_apply, pow_two, m, TopologicalSpace.Opens.coe_mk]
    have hg : (eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m).toReal ^ 2 =
        ∫ x, ‖x‖ ^ 2 * ‖u.val.snd x‖ ^ 2 ∂m := by
      rw [← Lp.norm_toLp _ hm, ← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, Real.inner_apply, ← pow_two, mul_pow]
    rw [hp, hg]
    exact section5_linfty_h10_hardy d hd u hu
  have hreal : (eLpNorm u.val.fst 2 m).toReal ≤
      2 * (eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m).toReal := by
    nlinarith only [hsq, ENNReal.toReal_nonneg
      (a := eLpNorm u.val.fst 2 m), ENNReal.toReal_nonneg
      (a := eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m)]
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (ENNReal.mul_ne_top (by norm_num) hm.eLpNorm_ne_top)).mp
  simpa only [m, TopologicalSpace.Opens.coe_mk, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hreal

end PaperFormalization.Internal

end
