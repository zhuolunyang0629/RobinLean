module

public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import Mathlib.Analysis.Real.Sqrt

/-! Scalar disk geometry and a global Lipschitz extension of its local graph. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem dongli_sqrt_graph_lipschitz_aux (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    |(1 - Real.sqrt (1 - a ^ 2)) - (1 - Real.sqrt (1 - b ^ 2))| ≤ |a - b| := by
  have hpa : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hpb : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hsa : 1 / 2 ≤ Real.sqrt (1 - a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsb : 1 / 2 ≤ Real.sqrt (1 - b ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsum : 1 ≤ Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) := by linarith
  have hid : (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) *
      (Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2)) = (b - a) * (b + a) := by
    nlinarith [Real.sq_sqrt hpa, Real.sq_sqrt hpb]
  have hba : |b + a| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hbound : |Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)| ≤ |a - b| := calc
    _ ≤ |Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)| *
        (Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2)) :=
      le_mul_of_one_le_right (abs_nonneg _) hsum
    _ = |(Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) *
        (Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2))| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt (1 - a ^ 2) +
        Real.sqrt (1 - b ^ 2) by linarith)]
    _ = |b - a| * |b + a| := by rw [hid, abs_mul]
    _ ≤ |a - b| := by rw [abs_sub_comm b a]; nlinarith [abs_nonneg (a - b)]
  rw [show (1 - Real.sqrt (1 - a ^ 2)) - (1 - Real.sqrt (1 - b ^ 2)) =
    -(Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - b ^ 2)) by ring, abs_neg]
  exact hbound

theorem dongli_disk_graph_extension :
    ∃ ψ : dongli_E 1 → ℝ, LipschitzWith (Real.toNNReal 4) ψ ∧
      ∀ u : dongli_E 1, ‖u‖ ≤ 1 / 2 → ψ u = 1 - Real.sqrt (1 - ‖u‖ ^ 2) := by
  have hlocal : LipschitzOnWith 1
      (fun u : dongli_E 1 => 1 - Real.sqrt (1 - ‖u‖ ^ 2))
      (Metric.closedBall 0 (1 / 2)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hu' : ‖u‖ ≤ 1 / 2 := by simpa using hu
    have hv' : ‖v‖ ≤ 1 / 2 := by simpa using hv
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    simpa only [dist_eq_norm] using
      (dongli_sqrt_graph_lipschitz_aux ‖u‖ ‖v‖ (norm_nonneg _) hu'
        (norm_nonneg _) hv').trans (abs_norm_sub_norm_le u v)
  exact hlocal.extend_real.elim fun ψ hψ =>
    ⟨ψ, hψ.1.weaken (by norm_num), fun u hu => (hψ.2 (by simpa using hu)).symm⟩

theorem dongli_disk_graph_iff (a t : ℝ) (ht : t < 1) :
    a ^ 2 + (t - 1) ^ 2 < 1 ↔ 1 - Real.sqrt (1 - a ^ 2) < t := by
  have ht' : 0 ≤ 1 - t := by linarith
  rw [sub_lt_comm, Real.lt_sqrt ht']
  constructor <;> intro h <;> nlinarith

theorem dongli_nonvacuity_radius (θ : ℝ) (hθ : 0 < θ) :
    0 < min (1 / 16 : ℝ) (θ / 16) ∧
    min (1 / 16 : ℝ) (θ / 16) ≤ 1 / 16 ∧
    min (1 / 16 : ℝ) (θ / 16) ≤ 1 ∧
    ∀ r : ℝ, 0 < r → r ≤ min (1 / 16 : ℝ) (θ / 16) → 2 * r ≤ θ := by
  refine ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by norm_num)
  · intro r hr hr'
    have h := hr'.trans (min_le_right _ _)
    linarith

theorem dongli_disk_positive_cylinder (r a t : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 16) (ha : 0 ≤ a) (ha' : a < r)
    (ht : 0 < t) (ht' : t < 4 * r) :
    a ^ 2 + (r ^ 2 + t - 1) ^ 2 < 1 := by
  have hr2 : r ^ 2 ≤ r / 16 := by nlinarith
  have hT : r ^ 2 + t < 1 := by linarith
  have hT0 : 0 < r ^ 2 + t := by positivity
  have ha2 : a ^ 2 < r ^ 2 := by nlinarith
  have hTT : (r ^ 2 + t) ^ 2 < r ^ 2 + t := by nlinarith
  nlinarith

theorem dongli_disk_lower_exclusion (r a t : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 16) (ht : t < -(4 * r)) :
    ¬ a ^ 2 + (r ^ 2 + t - 1) ^ 2 < 1 := by
  have hr2 : r ^ 2 ≤ r / 16 := by nlinarith
  have hT : r ^ 2 + t < 0 := by linarith
  nlinarith [sq_nonneg a, sq_nonneg (r ^ 2 + t)]

theorem dongli_disk_negative_strip (r a t : ℝ)
    (h : a ^ 2 + (r ^ 2 + t - 1) ^ 2 < 1) : -(r ^ 2) < t := by
  nlinarith [sq_nonneg a, sq_nonneg (r ^ 2 + t)]

end PaperFormalization.Internal

end
