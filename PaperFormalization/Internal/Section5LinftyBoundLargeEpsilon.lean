module

public import PaperFormalization.Internal.Section5WeightedBoundsAE
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform ellipticity and forcing control for large epsilon -/

set_option autoImplicit false

public section
open MeasureTheory
open scoped ENNReal
open PaperFormalization.Section5
namespace PaperFormalization.Internal

/-- The large-ε normalized diffusion has ellipticity constants 1 and 2. -/
theorem section5_linfty_large_epsilon_ellipticity
    (ε r : ℝ) (hε : 1 ≤ ε) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ (ε + r ^ 2) / ε ∧ (ε + r ^ 2) / ε ≤ 2 := by
  have he : 0 < ε := lt_of_lt_of_le zero_lt_one hε
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1]
  constructor
  · apply (le_div_iff₀ he).2
    nlinarith only [sq_nonneg r]
  · apply (div_le_iff₀ he).2
    linarith only [hr2, hε]

/-- Dividing the frozen forcing weight by ε costs at most 2 for ε≥1. -/
theorem section5_linfty_large_epsilon_weight
    (ε r s : ℝ) (hε : 1 ≤ ε) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    (ε + r ^ 2) ^ (1 - s) / ε ≤ 2 := by
  have he : 0 < ε := lt_of_lt_of_le zero_lt_one hε
  have hb : 1 ≤ ε + r ^ 2 := hε.trans (le_add_of_nonneg_right (sq_nonneg r))
  calc
    (ε + r ^ 2) ^ (1 - s) / ε ≤ (ε + r ^ 2) / ε := by
      apply div_le_div_of_nonneg_right _ he.le
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hb (show 1 - s ≤ 1 by linarith only [hs])
    _ ≤ 2 := (section5_linfty_large_epsilon_ellipticity ε r hε hr hr1).2

/-- Pointwise forcing reduction, for either of the two frozen radial exponents. -/
theorem section5_linfty_large_epsilon_pointwise
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ε r τ s M : ℝ) (v : V) (hε : 1 ≤ ε) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hv : ‖v‖ ≤ M * (r ^ τ * (ε + r ^ 2) ^ (1 - s))) :
    ‖ε⁻¹ • v‖ ≤ 2 * M * r ^ τ := by
  have he : 0 < ε := lt_of_lt_of_le zero_lt_one hε
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le)]
  calc
    ε⁻¹ * ‖v‖ ≤ ε⁻¹ * (M * (r ^ τ * (ε + r ^ 2) ^ (1 - s))) :=
      mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr he.le)
    _ = (M * r ^ τ) * ((ε + r ^ 2) ^ (1 - s) / ε) := by ring
    _ ≤ (M * r ^ τ) * 2 :=
      mul_le_mul_of_nonneg_left
        (section5_linfty_large_epsilon_weight ε r s hε hr hr1 hs)
        (mul_nonneg hM (Real.rpow_nonneg hr _))
    _ = 2 * M * r ^ τ := by ring

/-- A finite frozen weighted norm gives the uniform punctured a.e. forcing bound. -/
theorem section5_linfty_large_epsilon_forcing
    (d : ℕ) (ε τ s : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε) (hs : 0 ≤ s)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : EuclideanSpace ℝ (Fin d) → V)
    (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1 \ {0})))
    (hfinite : section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤) :
    ∀ᵐ t ∂volume.restrict (Metric.ball 0 1 \ {0}),
      ‖ε⁻¹ • F t‖ ≤
        2 * (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal * ‖t‖ ^ τ := by
  let M := (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hbound := (section5_weighted_ae_bound d ε hε τ s M (Metric.ball 0 1) V F hM hF).1
    (show section5WeightedNorm ε hε τ s (Metric.ball 0 1) F ≤ ENNReal.ofReal M by
      rw [ENNReal.ofReal_toReal (ne_of_lt hfinite)])
  filter_upwards [hbound, ae_restrict_mem
    (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))))]
    with t ht hmem
  have hr1 : ‖t‖ ≤ 1 := by
    have : ‖t‖ < 1 := by simpa using hmem.1
    exact this.le
  exact section5_linfty_large_epsilon_pointwise ε ‖t‖ τ s M (F t)
    hε1 (norm_nonneg t) hr1 hs hM ht

/-- In positive dimension the omitted origin does not change restricted volume. -/
theorem section5_linfty_restrict_puncture
    (d : ℕ) (hd : 1 ≤ d) (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume.restrict (S \ {0}) = volume.restrict S := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Set.sdiff_eq, Set.inter_comm, ← Measure.restrict_restrict
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl,
    restrict_compl_singleton]

/-- Uniform forcing control on the whole ball, using local integrability from the equation. -/
theorem section5_linfty_large_epsilon_forcing_ball
    (d : ℕ) (hd : 1 ≤ d) (ε τ s : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε) (hs : 0 ≤ s)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : EuclideanSpace ℝ (Fin d) → V)
    (hF : LocallyIntegrableOn F (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤) :
    ∀ᵐ t ∂volume.restrict (Metric.ball 0 1),
      ‖ε⁻¹ • F t‖ ≤
        2 * (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal * ‖t‖ ^ τ := by
  have hm := section5_linfty_restrict_puncture d hd (Metric.ball 0 1)
  have hmeas : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1 \ {0})) := by
    rw [hm]
    exact hF.aestronglyMeasurable
  have hbound := section5_linfty_large_epsilon_forcing d ε τ s hε hε1 hs V F hmeas hfinite
  rwa [hm] at hbound

end PaperFormalization.Internal

end
