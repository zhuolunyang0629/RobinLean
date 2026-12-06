module

public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

/-- Orthogonal coordinates followed by a translation preserve Euclidean volume. -/
theorem dongli_c1beta_coordinates_measurePreserving {d : ℕ} (o : dongli_E d)
    (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) :
    MeasurePreserving (fun z => (Q (z - o)).ofLp) :=
  (WithLp.volume_preserving_ofLp (dongli_E (d - 1)) ℝ).comp
    (Q.measurePreserving.comp (measurePreserving_sub_right volume o))

/-- The volume bound needs only containment in a horizontal ball times a thin interval. -/
theorem dongli_c1beta_strip_volume_le {d : ℕ} (o : dongli_E d)
    (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) (S : Set (dongli_E d)) (r δ : ℝ)
    (hS : ∀ z ∈ S, ‖(Q (z - o)).ofLp.1‖ < r ∧
      -(2 * δ) < (Q (z - o)).ofLp.2 ∧ (Q (z - o)).ofLp.2 < 0) :
    volume S ≤ volume (Metric.ball (0 : dongli_E (d - 1)) r) * ENNReal.ofReal (2 * δ) := by
  let F : dongli_E d → dongli_E (d - 1) × ℝ := fun z => (Q (z - o)).ofLp
  have hsub : S ⊆ F ⁻¹' (Metric.ball (0 : dongli_E (d - 1)) r ×ˢ Set.Ioo (-(2 * δ)) 0) := by
    intro z hz
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using (hS z hz).1,
      (hS z hz).2⟩
  calc
    volume S ≤ volume (F ⁻¹' (Metric.ball (0 : dongli_E (d - 1)) r ×ˢ Set.Ioo (-(2 * δ)) 0)) :=
      measure_mono hsub
    _ = volume (Metric.ball (0 : dongli_E (d - 1)) r) * volume (Set.Ioo (-(2 * δ)) 0) := by
      rw [(dongli_c1beta_coordinates_measurePreserving o Q).measure_preimage
        (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet]
      exact Measure.prod_prod _ _
    _ = _ := by rw [Real.volume_Ioo]; simp only [sub_neg_eq_add, zero_add]

/-- Moving the origin inward subtracts δ from the vertical coordinate. -/
theorem dongli_c1beta_shift_coordinates {d : ℕ} (x z : dongli_E d)
    (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) (δ : ℝ) :
    (Q (z - (x + Q.symm (WithLp.toLp 2 (0, δ))))).ofLp =
      ((Q (z - x)).ofLp.1, (Q (z - x)).ofLp.2 - δ) := by
  have he : Q (z - (x + Q.symm (WithLp.toLp 2 (0, δ)))) =
      Q (z - x) - WithLp.toLp 2 (0, δ) := by simp only [map_sub, map_add, Q.apply_symm_apply]; abel
  rw [he]
  apply Prod.ext <;> simp

end PaperFormalization.Internal

end
