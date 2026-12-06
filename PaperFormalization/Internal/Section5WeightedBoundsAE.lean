module

public import PaperFormalization.Frozen.Section5WeightedNorm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A.e. characterization of the Section 5 weighted norm -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

private theorem measurable_nonneg_rpow {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (p : ℝ) :
    Measurable (fun x => f x ^ p) := by
  have hz : MeasurableSet {x | f x = 0} :=
    measurableSet_preimage hf (measurableSet_singleton 0)
  have hexp : Measurable (fun x => Real.exp (Real.log (f x) * p)) :=
    Real.measurable_exp.comp ((Real.measurable_log.comp hf).mul_const p)
  convert (Measurable.ite hz measurable_const hexp) using 1
  funext x
  rw [Real.rpow_def_of_nonneg (hfn x) p]

/-- The weighted essential supremum is equivalent to its a.e. pointwise bound on measurable inputs. -/
theorem section5_weighted_ae_bound
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (σ s K : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (V : Type) [SeminormedAddCommGroup V]
    (F : EuclideanSpace ℝ (Fin d) → V) (hK : 0 ≤ K)
    (hF : AEStronglyMeasurable F (volume.restrict (S \ {0}))) :
    (PaperFormalization.Section5.section5WeightedNorm ε hε σ s S F ≤ ENNReal.ofReal K ↔
      ∀ᵐ t ∂volume.restrict (S \ {0}),
        ‖F t‖ ≤ K * (‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s))) := by
  let μ := volume.restrict (S \ {0})
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t => ‖t‖ ^ σ * (ε + ‖t‖ ^ 2) ^ (1 - s)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ‖F t‖ / w t
  have hwmeas : Measurable w := by
    dsimp [w]
    have hnorm : Measurable (fun t : EuclideanSpace ℝ (Fin d) => ‖t‖) := measurable_norm
    have hbase : Measurable (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) := by
      fun_prop
    have hpow1 := measurable_nonneg_rpow (fun t : EuclideanSpace ℝ (Fin d) => ‖t‖)
      hnorm (fun _ => norm_nonneg _) σ
    have hpow2 := measurable_nonneg_rpow
      (fun t : EuclideanSpace ℝ (Fin d) => ε + ‖t‖ ^ 2) hbase
      (fun t => add_nonneg hε.le (sq_nonneg ‖t‖)) (1 - s)
    exact hpow1.mul hpow2
  have hq : AEStronglyMeasurable q μ := by
    dsimp [q, μ]
    exact hF.norm.div₀ hwmeas.aestronglyMeasurable
  have hqnonneg (t : EuclideanSpace ℝ (Fin d)) : 0 ≤ q t := by
    dsimp [q, w]
    positivity
  have hzero : μ ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))]
    simp
  have hne : ∀ᵐ t ∂μ, t ≠ 0 := by
    rw [ae_iff]
    have hset : {t : EuclideanSpace ℝ (Fin d) | ¬ t ≠ 0} = ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext t
      simp
    rw [hset]
    exact hzero
  have hwpos (t : EuclideanSpace ℝ (Fin d)) (ht : t ≠ 0) : 0 < w t := by
    dsimp [w]
    have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht
    have hqpos : 0 < ε + ‖t‖ ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
    exact mul_pos (Real.rpow_pos_of_pos htn σ) (Real.rpow_pos_of_pos hqpos (1 - s))
  change eLpNorm q ∞ μ ≤ ENNReal.ofReal K ↔ _
  constructor
  · intro hnorm
    have hess : eLpNormEssSup q μ ≤ ENNReal.ofReal K := by
      rw [← eLpNorm_exponent_top hq]
      exact hnorm
    have hqbound : ∀ᵐ t ∂μ, q t ≤ K := by
      filter_upwards [enorm_ae_le_eLpNormEssSup q μ] with t ht
      apply (ENNReal.ofReal_le_ofReal_iff hK).mp
      rw [← Real.enorm_eq_ofReal (hqnonneg t)]
      exact ht.trans hess
    filter_upwards [hqbound, hne] with t ht htnz
    have h := (div_le_iff₀ (hwpos t htnz)).mp ht
    simpa [q, w] using h
  · intro hbound
    have hqbound : ∀ᵐ t ∂μ, q t ≤ K := by
      filter_upwards [hbound, hne] with t ht htnz
      exact (div_le_iff₀ (hwpos t htnz)).mpr (by simpa [w] using ht)
    rw [eLpNorm_exponent_top hq]
    exact eLpNormEssSup_le_of_ae_bound (hqbound.mono fun t ht => by
      rwa [Real.norm_of_nonneg (hqnonneg t)])

end PaperFormalization.Internal
