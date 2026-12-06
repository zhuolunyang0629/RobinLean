module

public import PaperFormalization.Internal.GT836NormalLiftC1Beta
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Flat conormal estimate, helper: the lift of `-q̂` on `B(0,s/2)` with pointwise bounds -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- The lift of the flux `-q̂` on `B(0, s/2)`, with the pointwise bounds used later. -/
theorem gt836_v10b_lift (n : ℕ) (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (s : ℝ)
    (hs : 0 < s) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (qh : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ), 0 ≤ N →
    ContinuousOn qh {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} →
    (⨆ x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0}, ENNReal.ofReal |qh x|) +
      eHolderNorm β (fun x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} => qh x) ≤
        ENNReal.ofReal N →
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (hw : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), DifferentiableAt ℝ w x),
      ContDiffOn ℝ 1 w (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), x j = 0 →
        w x = 0 ∧ ∀ i : Fin n,
          (fderiv ℝ w x) (PiLp.single 2 i (1 : ℝ)) = if i = j then -qh x else 0) ∧
      Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2)) ⟨w, hw⟩ ≤
        ENNReal.ofReal (C₁ * N) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), |w x| ≤ C₁ * N) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2), ‖fderiv ℝ w x‖ ≤ C₁ * N) := by
  obtain ⟨C₁, hC₁, hlift⟩ := gt836_normal_lift n j β hβ0 hβ1 (s / 2) (by positivity)
  refine ⟨C₁, hC₁, ?_⟩
  intro qh N hN hqc hqN
  have h2s : (2 * (s / 2) : ℝ) = s := by ring
  have hqneg : (⨆ x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0},
      ENNReal.ofReal |-qh x|) +
      eHolderNorm β (fun x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} =>
        -qh x) ≤ ENNReal.ofReal N := by
    have hf : (fun x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} => -qh x) =
        (-1 : ℝ) • (fun x : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s | y j = 0} => qh x) := by
      funext x
      simp
    rw [hf, eHolderNorm_smul]
    simpa using hqN
  obtain ⟨w, hw, hwC, hwjet, hwn⟩ := hlift (fun x => -qh x)
    (by
      show ContinuousOn (fun x => -qh x)
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 2)) | x j = 0}
      rw [h2s]
      exact hqc.neg)
    (by
      show (⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 2)) | x j = 0},
          ENNReal.ofReal |-qh x|) +
        eHolderNorm β (fun x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 2)) |
          x j = 0} => -qh x) < ⊤
      rw [h2s]
      exact lt_of_le_of_lt hqneg ENNReal.ofReal_lt_top)
  have hwn' : Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
      ⟨w, hw⟩ ≤ ENNReal.ofReal (C₁ * N) := by
    refine hwn.trans ?_
    rw [ENNReal.ofReal_mul hC₁.le]
    gcongr
    show (⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 2)) | x j = 0},
        ENNReal.ofReal |-qh x|) +
      eHolderNorm β (fun x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (s / 2)) |
        x j = 0} => -qh x) ≤ ENNReal.ofReal N
    rw [h2s]
    exact hqneg
  refine ⟨w, hw, hwC, fun x hx hxj => hwjet x hx hxj, hwn', ?_, ?_⟩
  · intro x hx
    have h1 : ENNReal.ofReal ‖w x‖ ≤
        Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
          ⟨w, hw⟩ := by
      unfold Section2.section2C1BetaNorm Section3.section3SupNorm
      exact le_add_right (le_add_right
        (le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) =>
          ENNReal.ofReal ‖w y‖) ⟨x, hx⟩))
    have h2 := h1.trans hwn'
    rw [Real.norm_eq_abs] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  · intro x hx
    have h1 : ENNReal.ofReal ‖fderiv ℝ w x‖ ≤
        Section2.section2C1BetaNorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2))
          ⟨w, hw⟩ := by
      unfold Section2.section2C1BetaNorm Section3.section3SupNorm
      exact le_add_right (le_add_left
        (le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (s / 2) =>
          ENNReal.ofReal ‖fderiv ℝ w y‖) ⟨x, hx⟩))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans hwn')

end PaperFormalization.Internal

end
