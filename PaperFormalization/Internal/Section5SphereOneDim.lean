module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal
open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_sphere_one_dimensional : ∀ (R : ℝ) (hR : 0 < R),
    section5SphereProbability 1 (Nat.le_refl 1) R hR =
      (1 / 2 : ℝ≥0∞) • Measure.dirac
        (R • (PiLp.single 2 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac
        (-R • (PiLp.single 2 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) := by
  intro R hR
  let e : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 (1 : ℝ)
  let p : EuclideanSpace ℝ (Fin 1) := R • e
  let q : EuclideanSpace ℝ (Fin 1) := -(R • e)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.euclideanHausdorffMeasure 0
  have hnorm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hpnorm : ‖p‖ = R := by
    simp [p, e, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
    exact hR.le
  have hqnorm : ‖q‖ = R := by
    simp [q, e, norm_neg, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
    exact hR.le
  have hpq : p ≠ q := by
    intro hpq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hpq
    simp [p, q, e] at hcoord
    linarith
  have hsphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R = {p} ∪ {q} := by
    ext x
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hcoord : |x 0| = R := by
        simpa using (hnorm x).symm.trans hx
      have hsq : (x 0) ^ 2 = R ^ 2 := by
        calc
          (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs (x 0)).symm
          _ = R ^ 2 := congrArg (fun y : ℝ => y ^ 2) hcoord
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        apply PiLp.ext
        intro i
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst i
        simp [p, e, hpos]
      · right
        apply PiLp.ext
        intro i
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst i
        simp [q, e, hneg]
    · rintro (hp | hq)
      · rw [hp]
        exact hpnorm
      · rw [hq]
        exact hqnorm
  have hμH : μ = Measure.hausdorffMeasure 0 := by
    simp [μ]
  have hpoint (x : EuclideanSpace ℝ (Fin 1)) : μ {x} = 1 := by
    rw [hμH]
    exact Measure.hausdorffMeasure_zero_singleton x
  have hdisj : Disjoint ({p} : Set (EuclideanSpace ℝ (Fin 1))) {q} := by
    rw [Set.disjoint_left]
    intro x hxp hxq
    simp only [Set.mem_singleton_iff] at hxp hxq
    exact hpq (hxp.symm.trans hxq)
  have hmass : μ ({p} ∪ {q}) = 2 := by
    rw [measure_union hdisj (measurableSet_singleton q)]
    rw [hpoint p, hpoint q]
    norm_num
  have hrestrict : μ.restrict ({p} ∪ {q}) = Measure.dirac p + Measure.dirac q := by
    rw [Measure.restrict_union hdisj (measurableSet_singleton q),
      Measure.restrict_singleton, Measure.restrict_singleton]
    simp [hpoint]
  change (μ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R))⁻¹ •
    μ.restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R) = _
  rw [hsphere, hmass, hrestrict]
  norm_num [p, q, e]

end PaperFormalization.Internal

end
