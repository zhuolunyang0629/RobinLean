module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipschitz zero graphs for decreasing constraints

A continuous scalar constraint with a uniform decrease in the vertical variable
and a Lipschitz bound in the horizontal variable has a local Lipschitz zero graph.
The chart function is assigned zero outside its chart ball; only its restriction
to that ball is used.
-/

set_option autoImplicit false

public section

open scoped NNReal
namespace PaperFormalization.Internal

/-- A uniformly decreasing continuous constraint has a Lipschitz zero graph. -/
theorem gap_decreasing_zero_chart {E : Type*} [NormedAddCommGroup E]
    (F : E → ℝ → ℝ) (s c L : ℝ) (hs : 0 < s) (hc : 0 < c) (hL : 0 ≤ L)
    (hzero : F 0 0 = 0)
    (hcont : ∀ y, Continuous (F y))
    (hlip : ∀ y z t, ‖y‖ < s → ‖z‖ < s → |t| ≤ s →
      |F y t - F z t| ≤ L * ‖y - z‖)
    (hdec : ∀ y u v, ‖y‖ < s → |u| ≤ s → |v| ≤ s → u ≤ v →
      F y v ≤ F y u - c * (v - u)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∃ φ : E → ℝ,
      φ 0 = 0 ∧ LipschitzOnWith ⟨L / c, div_nonneg hL hc.le⟩ φ (Metric.ball 0 r) ∧
      ∀ y t, ‖y‖ < r → |t| < r → (F y t < 0 ↔ φ y < t) := by
  classical
  let r := min s (c * s / (2 * (L + 1)))
  have hr : 0 < r := lt_min hs (by positivity)
  have hrs : r ≤ s := min_le_left _ _
  have hsmall {y : E} (hy : ‖y‖ < r) : L * ‖y‖ < c * s := by
    have hny : ‖y‖ < c * s / (2 * (L + 1)) := lt_of_lt_of_le hy (min_le_right _ _)
    have hmul := (lt_div_iff₀ (show 0 < 2 * (L + 1) by positivity)).mp hny
    nlinarith only [hmul, norm_nonneg y, hL, mul_pos hc hs]
  have hroot (y : E) (hy : ‖y‖ < r) : ∃ t : ℝ, |t| ≤ s ∧ F y t = 0 := by
    have hys := lt_of_lt_of_le hy hrs
    have hf := hlip y 0 0 hys (by simpa using hs) (by simpa using hs.le)
    rw [hzero, sub_zero, sub_zero] at hf
    have hlo := hdec y (-s) 0 hys (by rw [abs_neg, abs_of_pos hs])
      (by simpa using hs.le) (by linarith only [hs])
    have hhi := hdec y 0 s hys (by simpa using hs.le) (by rw [abs_of_pos hs]) hs.le
    have hbound := hsmall hy
    have ha : F y s ≤ 0 := by linarith only [hhi, (abs_le.mp hf).2, hbound]
    have hb : 0 ≤ F y (-s) := by linarith only [hlo, (abs_le.mp hf).1, hbound]
    rcases intermediate_value_Icc' (show -s ≤ s by linarith only [hs])
      (hcont y).continuousOn ⟨ha, hb⟩ with ⟨t, ht, hft⟩
    exact ⟨t, abs_le.mpr ht, hft⟩
  let φ : E → ℝ := fun y => if hy : ‖y‖ < r then (hroot y hy).choose else 0
  have hφ (y : E) (hy : ‖y‖ < r) : |φ y| ≤ s ∧ F y (φ y) = 0 := by
    simpa only [φ, dite_eq_left hy] using (hroot y hy).choose_spec
  have hdiff (y z : E) (hy : ‖y‖ < r) (hz : ‖z‖ < r) :
      c * (φ z - φ y) ≤ L * ‖z - y‖ := by
    by_cases horder : φ y ≤ φ z
    · have hd := hdec y (φ y) (φ z) (lt_of_lt_of_le hy hrs)
        (hφ y hy).1 (hφ z hz).1 horder
      have hl := hlip z y (φ z) (lt_of_lt_of_le hz hrs) (lt_of_lt_of_le hy hrs) (hφ z hz).1
      rw [(hφ y hy).2] at hd
      rw [(hφ z hz).2] at hl
      linarith only [hd, (abs_le.mp hl).2]
    · have hh : φ z - φ y ≤ 0 := by linarith only [not_le.mp horder]
      exact (mul_nonpos_of_nonneg_of_nonpos hc.le hh).trans (mul_nonneg hL (norm_nonneg _))
  have hz : φ 0 = 0 := by
    have h0 : ‖(0 : E)‖ < r := by simpa using hr
    have hφ0 := hφ 0 h0
    by_cases he : φ 0 ≤ 0
    · have hd := hdec 0 (φ 0) 0 (lt_of_lt_of_le h0 hrs) hφ0.1 (by simpa using hs.le) he
      rw [hφ0.2, hzero] at hd
      nlinarith only [hd, hc, he]
    · have hd := hdec 0 0 (φ 0) (lt_of_lt_of_le h0 hrs) (by simpa using hs.le) hφ0.1 (not_le.mp he).le
      rw [hzero, hφ0.2] at hd
      nlinarith only [hd, hc, not_le.mp he]
  refine ⟨r, hr, hrs, φ, hz, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Real.dist_eq, dist_eq_norm]
    change |φ y - φ z| ≤ L / c * ‖y - z‖
    apply abs_le.mpr
    have h₁ := hdiff y z (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    have h₂ := hdiff z y (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    rw [norm_sub_rev z y] at h₁
    have hd : L / c * ‖y - z‖ = (L * ‖y - z‖) / c := by ring
    rw [hd]
    constructor
    · have hh : φ z - φ y ≤ L * ‖y - z‖ / c :=
        (le_div_iff₀ hc).mpr (by nlinarith only [h₁])
      linarith only [hh]
    · apply (le_div_iff₀ hc).mpr
      nlinarith only [h₂]
  · intro y t hy ht
    have hys := lt_of_lt_of_le hy hrs
    have hts : |t| ≤ s := (lt_of_lt_of_le ht hrs).le
    constructor
    · intro hneg
      by_contra hn
      have hd := hdec y t (φ y) hys hts (hφ y hy).1 (not_lt.mp hn)
      rw [(hφ y hy).2] at hd
      have hp := mul_nonneg hc.le (sub_nonneg.mpr (not_lt.mp hn))
      linarith only [hd, hp, hneg]
    · intro hgt
      have hd := hdec y (φ y) t hys (hφ y hy).1 hts hgt.le
      rw [(hφ y hy).2] at hd
      have hp := mul_pos hc (sub_pos.mpr hgt)
      linarith only [hd, hp]

end PaperFormalization.Internal
