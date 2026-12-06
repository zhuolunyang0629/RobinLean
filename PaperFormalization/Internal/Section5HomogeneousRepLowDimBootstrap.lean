module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the first-order scalar system used by the one-dimensional A01 proof. -/

set_option autoImplicit false

public section

open Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_smooth_system {S : Set ℝ} (hS : IsOpen S)
    {u h b : ℝ → ℝ} {m : ℝ} (hb : ContDiffOn ℝ ∞ b S)
    (hu : ContinuousOn u S) (hh : ContinuousOn h S)
    (hdu : ∀ x ∈ S, HasDerivAt u (b x * h x) x)
    (hdh : ∀ x ∈ S, HasDerivAt h (m * u x) x) :
    ContDiffOn ℝ ∞ u S ∧ ContDiffOn ℝ ∞ h S := by
  have huD : DifferentiableOn ℝ u S := fun x hx =>
    (hdu x hx).differentiableAt.differentiableWithinAt
  have hhD : DifferentiableOn ℝ h S := fun x hx =>
    (hdh x hx).differentiableAt.differentiableWithinAt
  have hfinite : ∀ n : ℕ, ContDiffOn ℝ n u S ∧ ContDiffOn ℝ n h S := by
    intro n
    induction n with
    | zero => exact ⟨contDiffOn_zero.mpr hu, contDiffOn_zero.mpr hh⟩
    | succ n ih =>
      have hbN : ContDiffOn ℝ (n : ℕ) b S := hb.of_le (by simp)
      have huN : ContDiffOn ℝ (n : ℕ) (deriv u) S :=
        (hbN.mul ih.2).congr (fun x hx => (hdu x hx).deriv)
      have hhN : ContDiffOn ℝ (n : ℕ) (deriv h) S :=
        (contDiffOn_const.mul ih.1).congr (fun x hx => (hdh x hx).deriv)
      constructor
      · rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
          contDiffOn_succ_iff_deriv_of_isOpen hS]
        exact ⟨huD, by simp, huN⟩
      · rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
          contDiffOn_succ_iff_deriv_of_isOpen hS]
        exact ⟨hhD, by simp, hhN⟩
  exact ⟨contDiffOn_infty.mpr (fun n => (hfinite n).1),
    contDiffOn_infty.mpr (fun n => (hfinite n).2)⟩



end PaperFormalization.Internal
