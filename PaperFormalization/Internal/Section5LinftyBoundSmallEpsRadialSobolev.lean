module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsH10Critical
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsHolder
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsHardyNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Lemma 5.3 for `0 < ε ≤ 1`: radial weighted Sobolev inequality -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The radial weighted Sobolev inequality on the actual frozen H10 closure. -/
theorem section5_linfty_i01_h10_radial_sobolev
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ))
        ∂volume.restrict (Metric.ball 0 1)) ≤
      C * eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2
        (volume.restrict (Metric.ball 0 1)) ^ (2 + 4 / (d : ℝ)) := by
  obtain ⟨S, _hS, hs⟩ := section5_linfty_i01_h10_radial_critical d hd
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hα : 0 ≤ 4 / (d : ℝ) := by positivity
  refine ⟨S ^ (2 : ℝ) * (2 : ℝ≥0) ^ (4 / (d : ℝ)) + 1, by positivity, ?_⟩
  intro u hu
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let W := eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2 m
  have hh := section5_linfty_i01_h10_hardy_norm d (by omega) u hu
  have hs' := hs u hu
  have hholder := section5_linfty_i01_weighted_holder m d hd (fun x => ‖x‖)
    u.val.fst measurable_norm.aestronglyMeasurable (Lp.aestronglyMeasurable _)
  simp only [enorm_norm] at hholder
  calc
    (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) * ‖u.val.fst x‖ₑ ^ (2 + 4 / (d : ℝ)) ∂m) ≤
        eLpNorm (fun x => ‖x‖ * u.val.fst x) ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞) m ^ (2 : ℝ) *
          eLpNorm u.val.fst 2 m ^ (4 / (d : ℝ)) := hholder
    _ ≤ ((S : ℝ≥0∞) * W) ^ (2 : ℝ) * ((2 : ℝ≥0∞) * W) ^ (4 / (d : ℝ)) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hs' (by norm_num)) (ENNReal.rpow_le_rpow hh hα)
    _ = ((S ^ (2 : ℝ) * (2 : ℝ≥0) ^ (4 / (d : ℝ)) : ℝ≥0) : ℝ≥0∞) *
          W ^ (2 + 4 / (d : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hα,
        ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hα, ENNReal.coe_mul,
        ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_rpow_of_nonneg _ hα]
      norm_num only [ENNReal.coe_ofNat]
      ring
    _ ≤ ((S ^ (2 : ℝ) * (2 : ℝ≥0) ^ (4 / (d : ℝ)) + 1 : ℝ≥0) : ℝ≥0∞) *
          W ^ (2 + 4 / (d : ℝ)) := by gcongr; exact le_add_of_nonneg_right zero_le_one

end PaperFormalization.Internal

end
