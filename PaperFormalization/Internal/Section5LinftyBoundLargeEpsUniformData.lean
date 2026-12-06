module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Uniform scalar forcing norm with its constant chosen before epsilon -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- A scalar forcing norm constant is chosen before epsilon and the weight parameter. -/
theorem section5_linfty_i02_exists_scalar_norm_constant
    (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε s : ℝ) (hε : 0 < ε), 1 ≤ ε → 0 ≤ s →
      ∀ (G : E d → ℝ), LocallyIntegrableOn G (Metric.ball 0 1) volume →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞)
        (volume.restrict (Metric.ball 0 1))).toReal ≤
        C * (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal := by
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let R : E d → ℝ := fun x => ‖x‖ ^ (σ - 1)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := zero_lt_one.trans_le hdR
  have hτ : 0 < (d : ℝ) + (σ - 1) * d := by nlinarith only [mul_pos hσ hdpos]
  have hRm : AEStronglyMeasurable R m :=
    AEStronglyMeasurable.mono
      (le_of_eq (BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm))
      (section5_linfty_radial_integrable d hd (σ - 1) (by linarith only [hdR, hσ])).aestronglyMeasurable
  have hR : MemLp R (d : ℝ≥0∞) m := by
    have h := section5_linfty_radial_data_memLp d hd (σ - 1) 1 d (by norm_num)
      hdpos hτ ℝ R hRm (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul])
    simpa only [ENNReal.ofReal_natCast] using h
  let N := (eLpNorm R (d : ℝ≥0∞) m).toReal
  refine ⟨2 * N + 1, by dsimp only [N]; positivity, ?_⟩
  intro ε s hε hε1 hs G hG hfinite
  let M := (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have h2M : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
  have hGd := section5_linfty_i02_scalar_memLp_dimension d hd ε σ s hε hε1 hσ hs G hG hfinite
  have hb := section5_linfty_large_epsilon_forcing_ball d hd ε (σ - 1) s hε hε1 hs
    ℝ G hG hfinite
  have hn : eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m ≤
      ENNReal.ofReal (2 * M) * eLpNorm R (d : ℝ≥0∞) m := by
    calc
      eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m ≤
          eLpNorm (fun x => (2 * M) * R x) (d : ℝ≥0∞) m := by
        apply eLpNorm_mono_ae hGd.aestronglyMeasurable
        filter_upwards [hb] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg h2M (Real.rpow_nonneg (norm_nonneg x) _))]
        exact hx
      _ = _ := by
        change eLpNorm ((2 * M) • R) (d : ℝ≥0∞) m = _
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg h2M]
  have hi : (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal ≤ (2 * M) * N := by
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.eLpNorm_ne_top) hn
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2M] using ht
  exact hi.trans (by nlinarith only [hM])

end PaperFormalization.Internal

end
