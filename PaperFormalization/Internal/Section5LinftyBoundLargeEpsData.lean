module

public import PaperFormalization.Internal.Section5LinftyBoundEnergy
public import PaperFormalization.Internal.Section5LinftyBoundData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large-epsilon forcing spaces and the normalized H10 energy identity -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- In dimension at least two the source data supply both L² hypotheses of
the H¹₀ energy identity, with no additional forcing assumption. -/
theorem section5_linfty_i02_data_memLp_two
    (d : ℕ) (hd : 2 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : 1 ≤ ε) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤) :
    MemLp F 2 (volume.restrict (Metric.ball 0 1)) ∧
      MemLp G 2 (volume.restrict (Metric.ball 0 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hFn := section5_linfty_large_epsilon_data_memLp_two d (by omega) ε σ s
    hε hε1 hs (by linarith only [hdR, hσ]) (E d) F hu.1 hF
  have hGn := section5_linfty_large_epsilon_data_memLp_two d (by omega) ε (σ - 1) s
    hε hε1 hs (by linarith only [hdR, hσ]) ℝ G hu.2.1 hG
  constructor
  · simpa only [Pi.smul_def, smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using hFn.const_smul ε
  · simpa only [Pi.smul_def, smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using hGn.const_smul ε

/-- The normalized vector forcing is essentially bounded by twice its frozen norm. -/
theorem section5_linfty_i02_forcing_memLp_top
    (d : ℕ) (hd : 1 ≤ d) (ε σ s : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε)
    (hσ : 0 < σ) (hs : 0 ≤ s)
    (F : E d → E d) (hF : LocallyIntegrableOn F (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤) :
    MemLp (fun x => ε⁻¹ • F x) ∞ (volume.restrict (Metric.ball 0 1)) ∧
    eLpNorm (fun x => ε⁻¹ • F x) ∞ (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal (2 * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal) := by
  let M := 2 * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal
  have hM : 0 ≤ M := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hb := section5_linfty_large_epsilon_forcing_ball d hd ε σ s hε hε1 hs
    (E d) F hF hfinite
  have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖ε⁻¹ • F x‖ ≤ M := by
    filter_upwards [hb, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
    have hx1 : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hmem).le
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (norm_nonneg x) hx1 hσ.le) hM).trans_eq (mul_one _))
  have hm : AEStronglyMeasurable (fun x => ε⁻¹ • F x)
      (volume.restrict (Metric.ball 0 1)) :=
    AEStronglyMeasurable.mono
      (le_of_eq (BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm))
      (hF.aestronglyMeasurable.const_smul ε⁻¹)
  refine ⟨memLp_top_of_bound hm M hbound, ?_⟩
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_bound hbound

/-- The normalized scalar forcing belongs to L^d for every σ>0. -/
theorem section5_linfty_i02_scalar_memLp_dimension
    (d : ℕ) (hd : 1 ≤ d) (ε σ s : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε)
    (hσ : 0 < σ) (hs : 0 ≤ s)
    (G : E d → ℝ) (hG : LocallyIntegrableOn G (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤) :
    MemLp (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) (volume.restrict (Metric.ball 0 1)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hτ : 0 < (d : ℝ) + (σ - 1) * d := by
    nlinarith only [mul_pos hσ hdR]
  have h := section5_linfty_large_epsilon_data_memLp d hd ε (σ - 1) s d
    hε hε1 hs hdR hτ ℝ G hG hfinite
  simpa only [smul_eq_mul, ENNReal.ofReal_natCast] using h

end PaperFormalization.Internal

end
