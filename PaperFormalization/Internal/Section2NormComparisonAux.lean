module

public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

/-- A finite coordinate supremum is bounded by a common coordinate bound. -/
theorem section2_gt_iSup_le_of_all {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) {a : ℝ}
    (h : ∀ i, g i ≤ a) : (⨆ i, g i) ≤ a := by
  change sSup (Set.range g) ≤ a
  apply csSup_le
  · exact ⟨g ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- The Euclidean norm is bounded by `sqrt n` times the largest coordinate magnitude. -/
theorem section2_gt_norm_le_sqrt_sup {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ≤ Real.sqrt n * ⨆ i : Fin n, |u i| := by
  simpa only [EuclideanSpace.basisFun_inner, Fintype.card_fin, Real.norm_eq_abs] using
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_le_card_mul_iSup_norm_inner u

/-- Evaluation on a unit coordinate vector is norm nonexpansive. -/
theorem section2_gt_eval_norm_le {n : ℕ}
    (L M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    ‖L (PiLp.single 2 i (1 : ℝ)) - M (PiLp.single 2 i (1 : ℝ))‖ ≤ ‖L - M‖ := by
  let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
  calc
    ‖L e - M e‖ = ‖(L - M) e‖ := by simp [e]
    _ ≤ ‖L - M‖ * ‖e‖ := (L - M).le_opNorm e
    _ = ‖L - M‖ := by
      rw [show e = EuclideanSpace.basisFun (Fin n) ℝ i by simp [e]]
      simp [EuclideanSpace.basisFun]

/-- Evaluation on a unit coordinate vector is also nonexpansive for `edist`. -/
theorem section2_gt_eval_edist_le {n : ℕ}
    (L M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    edist (L (PiLp.single 2 i (1 : ℝ))) (M (PiLp.single 2 i (1 : ℝ))) ≤ edist L M := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (section2_gt_eval_norm_le L M i)

/-- The norm of the difference of scalar derivatives equals the norm of the gradient difference. -/
theorem section2_gt_fderiv_sub_norm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ = ‖gradient f x - gradient f y‖ := by
  calc
    ‖fderiv ℝ f x - fderiv ℝ f y‖ =
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient f x - gradient f y)‖ := by
      congr 1
      rw [map_sub, toDual_gradient, toDual_gradient]
    _ = ‖gradient f x - gradient f y‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map _


end PaperFormalization.Internal

end
