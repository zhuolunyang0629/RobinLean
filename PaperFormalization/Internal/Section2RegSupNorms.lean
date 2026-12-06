module

public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperFormalization.Internal.LipschitzBoundaryPositive
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Filter.IsBounded

/-!
# Section 2 supremum and essential-supremum identifications

Positive measure in every relative neighborhood identifies continuous pointwise
suprema with essential suprema. This file records the boundary and volume cases
used by the Section 2 regularity argument.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
open PaperFormalization

namespace PaperFormalization.Internal


private theorem section3SupNorm_eq_eLpNormEssSup_of_continuousOn
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμS : ∀ᵐ x ∂μ, x ∈ S)
    (hlocal : ∀ x ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r))
    (hf : ContinuousOn f S) :
    Section3.section3SupNorm S f = eLpNormEssSup f μ := by
  classical
  have hfbdd : Filter.IsCoboundedUnder (· ≤ ·) (ae μ) (fun y => ‖f y‖ₑ) := by
    change Filter.IsCobounded (· ≤ ·) (Filter.map (fun y => ‖f y‖ₑ) (ae μ))
    exact ⟨0, fun _ _ => bot_le⟩
  have hupper : eLpNormEssSup f μ ≤ Section3.section3SupNorm S f := by
    rw [eLpNormEssSup_eq_essSup_enorm, Section3.section3SupNorm]
    apply essSup_le_of_ae_le _ _ hfbdd
    filter_upwards [hμS] with x hx
    exact le_iSup_of_le ⟨x, hx⟩ (by
      rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs])
  have hpoint (x : S) : ENNReal.ofReal ‖f x‖ ≤ eLpNormEssSup f μ := by
    by_contra hnot
    have hlt : eLpNormEssSup f μ < ENNReal.ofReal ‖f x‖ := lt_of_not_ge hnot
    by_cases htop : eLpNormEssSup f μ = ∞
    · simp [htop] at hlt
    have hreal : (eLpNormEssSup f μ).toReal < ‖f x‖ := by
      rw [← ENNReal.ofReal_toReal htop] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hlt
    let r : ℝ := (‖f x‖ - (eLpNormEssSup f μ).toReal) / 2
    have hrealAbs : (eLpNormEssSup f μ).toReal < |f x| := by
      simpa only [Real.norm_eq_abs] using hreal
    have hr : 0 < r := by dsimp [r]; linarith
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
      (hf.norm.continuousWithinAt x.2) r hr
    have hpos := hlocal x.1 x.2 δ hδ
    have hAE : ∀ᵐ y ∂μ, y ∈ S ∧ ‖f y‖ₑ ≤ eLpNormEssSup f μ := by
      filter_upwards [hμS, enorm_ae_le_eLpNormEssSup f μ] with y hyS hy
      exact ⟨hyS, hy⟩
    obtain ⟨y, hyball, hyAE⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hAE)
    have hdist := hcont hyAE.1 (by simpa [Metric.mem_ball, dist_comm] using hyball)
    have hgap : (eLpNormEssSup f μ).toReal < ‖f y‖ := by
      have hdist' : |‖f y‖ - ‖f x‖| < r := by simpa [Real.dist_eq] using hdist
      have hxnorm : ‖f x‖ = |f x| := Real.norm_eq_abs _
      have hynorm : ‖f y‖ = |f y| := Real.norm_eq_abs _
      rw [hxnorm, hynorm] at hdist'
      rcases abs_lt.mp hdist' with ⟨hlo, _⟩
      dsimp [r] at hlo
      have hgap' : (eLpNormEssSup f μ).toReal < |f y| := by linarith
      simpa only [Real.norm_eq_abs] using hgap'
    have hyen : ENNReal.ofReal ‖f y‖ ≤ eLpNormEssSup f μ := by
      simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] using hyAE.2
    have hltEn : eLpNormEssSup f μ < ENNReal.ofReal ‖f y‖ := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hgap
    exact (not_lt_of_ge hyen) hltEn
  apply le_antisymm
  · rw [Section3.section3SupNorm]
    exact iSup_le fun x => hpoint x
  · exact hupper

/-- Every boundary ball centered at a Lipschitz boundary point has positive
normalized surface measure. -/
theorem section2_boundary_full_support : ∀
    (n : ℕ), 2 ≤ n → ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), Geometry.has_lipschitz_boundary W →
  ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))), ∀ r : ℝ, 0 < r → 0 < (Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) (Metric.ball x r) := by
  intro n hn W hW x hx r hr
  simpa [Measure.restrict_apply, measurableSet_ball, Set.inter_comm] using
    euclideanHausdorffMeasure_frontier_inter_ball_pos hn hW hx hr

/-- On a Lipschitz boundary, the pointwise supremum of a continuous representative
is its essential supremum with respect to normalized surface measure. -/
theorem section2_boundary_sup_esssup : ∀
    (n : ℕ), 2 ≤ n → ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), Geometry.has_lipschitz_boundary W →
  ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))),
    ContinuousOn f (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) →
    f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
    Section3.section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) f = eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
  intro n hn W hW f φ hf hφ
  have hμS : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))), x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hlocal : ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))), ∀ r : ℝ, 0 < r →
      0 < (Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) (Metric.ball x r) := by
    exact section2_boundary_full_support n hn W hW
  calc
    Section3.section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) f = eLpNormEssSup f ((Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) :=
      section3SupNorm_eq_eLpNormEssSup_of_continuousOn hμS hlocal hf
    _ = eLpNormEssSup (φ : EuclideanSpace ℝ (Fin n) → ℝ) ((Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := eLpNormEssSup_congr_ae hφ
    _ = eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := (eLpNorm_exponent_top (Lp.aestronglyMeasurable φ)).symm

private theorem volume_restrict_open_ball_pos_of_mem_closure
    {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ} (hr : 0 < r) :
    0 < (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) (Metric.ball x r) := by
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  have hne : (Metric.ball x r ∩ (W : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    obtain ⟨y, hyW, hydist⟩ := Metric.mem_closure_iff.mp hx r hr
    exact ⟨y, Metric.mem_ball.mpr (by simpa [dist_comm] using hydist), hyW⟩
  have hopen : IsOpen (Metric.ball x r ∩ (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.isOpen_ball.inter W.isOpen
  exact hopen.measure_pos volume hne

/-- A continuous representative on the closure of an open set has the same
supremum as its ambient-volume essential supremum on the open set. -/
theorem section2_continuous_representative_sup : ∀
    (n : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (u v : EuclideanSpace ℝ (Fin n) → ℝ),
  ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n)))) →
  v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] u →
  AEStronglyMeasurable u (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
  Section3.section3SupNorm (closure (W : Set (EuclideanSpace ℝ (Fin n)))) v =
    eLpNorm u ∞ (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro n W u v hv hEq hu
  have hμS : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))) :=
    (ae_restrict_mem W.isOpen.measurableSet).mono fun x hx => subset_closure hx
  have hlocal : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), ∀ r : ℝ, 0 < r →
      0 < (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) (Metric.ball x r) := by
    intro x hx r hr
    exact volume_restrict_open_ball_pos_of_mem_closure hx hr
  calc
    Section3.section3SupNorm (closure (W : Set (EuclideanSpace ℝ (Fin n)))) v =
        eLpNormEssSup v (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
      section3SupNorm_eq_eLpNormEssSup_of_continuousOn hμS hlocal hv
    _ = eLpNormEssSup u (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
      eLpNormEssSup_congr_ae hEq
    _ = eLpNorm u ∞ (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
      (eLpNorm_exponent_top hu).symm

end PaperFormalization.Internal
