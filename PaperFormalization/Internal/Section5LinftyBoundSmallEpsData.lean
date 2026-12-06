module

public import PaperFormalization.Internal.Section5LinftyBoundData
public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Source data for the small-epsilon range `0 < ε ≤ 1` -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The small-epsilon source weight is at most two on the unit ball. -/
theorem section5_linfty_i01_weight
    (ε r s : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (ε + r ^ 2) ^ (1 - s) ≤ 2 := by
  have hb : ε + r ^ 2 ≤ 2 := by nlinarith only [hε1, hr, hr1]
  have hp : 0 ≤ 1 - s := by linarith only [hs1]
  calc
    (ε + r ^ 2) ^ (1 - s) ≤ (2 : ℝ) ^ (1 - s) :=
      Real.rpow_le_rpow (add_nonneg hε.le (sq_nonneg r)) hb hp
    _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])
    _ = 2 := Real.rpow_one _

/-- Source weighted data give a radial bound on the whole ball, uniformly in
small epsilon. The puncture is removed using positive-dimensional volume. -/
theorem section5_linfty_i01_forcing_ball
    (d : ℕ) (hd : 1 ≤ d) (ε τ s : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (V : Type) [NormedAddCommGroup V]
    (F : E d → V) (hF : LocallyIntegrableOn F (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 1),
      ‖F x‖ ≤ 2 * (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal * ‖x‖ ^ τ := by
  let M := (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal
  have hm := section5_linfty_restrict_puncture d hd (Metric.ball 0 1)
  have hmeas : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1 \ {0})) := by
    rw [hm]
    exact hF.aestronglyMeasurable
  have hb := (section5_weighted_ae_bound d ε hε τ s M (Metric.ball 0 1) V F
    ENNReal.toReal_nonneg hmeas).1 (by
      dsimp only [M]
      rw [ENNReal.ofReal_toReal hfinite.ne])
  rw [hm] at hb
  filter_upwards [hb, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
  have hx1 : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hmem).le
  calc
    ‖F x‖ ≤ M * (‖x‖ ^ τ * (ε + ‖x‖ ^ 2) ^ (1 - s)) := hx
    _ ≤ M * (‖x‖ ^ τ * 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (section5_linfty_i01_weight ε ‖x‖ s hε hε1 (norm_nonneg x) hx1 hs hs1)
        (Real.rpow_nonneg (norm_nonneg x) τ)) ENNReal.toReal_nonneg
    _ = 2 * M * ‖x‖ ^ τ := by ring

/-- In dimensions at least two, the source data supply the actual L2
forcing hypotheses of the proved H¹₀ energy identity. -/
theorem section5_linfty_i01_data_memLp_two
    (d : ℕ) (hd : 2 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤) :
    MemLp F 2 (volume.restrict (Metric.ball 0 1)) ∧
      MemLp G 2 (volume.restrict (Metric.ball 0 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · exact section5_linfty_radial_data_memLp_two d (by omega) σ _
      (by linarith only [hdR, hσ]) (E d) F hu.1.aestronglyMeasurable
      (section5_linfty_i01_forcing_ball d (by omega) ε σ s hε hε1 hs hs1 (E d) F hu.1 hF)
  · exact section5_linfty_radial_data_memLp_two d (by omega) (σ - 1) _
      (by linarith only [hdR, hσ]) ℝ G hu.2.1.aestronglyMeasurable
      (section5_linfty_i01_forcing_ball d (by omega) ε (σ - 1) s hε hε1 hs hs1 ℝ G hu.2.1 hG)

end PaperFormalization.Internal


end
