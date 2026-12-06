module

public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- Local derivative Hölder control and the global derivative bound give an all-pairs estimate
without any dependence on the number of patches. -/
theorem section2_all_pairs_gluing : ∀
    (n : ℕ) (β : ℝ≥0), 0 < β → ∀ (s A B H : ℝ),
  0 < s → 0 ≤ A → 0 ≤ B → 0 ≤ H →
  ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x),
  (∀ x ∈ S, ‖f x‖ ≤ A) →
  (∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ B) →
  (∀ x ∈ S, ∀ y ∈ S, dist x y < s →
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H * (dist x y) ^ (β : ℝ)) →
  section2C1BetaNorm β S ⟨f, hf⟩ ≤
    ENNReal.ofReal (A + B + max H (2 * B / s ^ (β : ℝ))) := by
  intro n β hβ s A B H hs hA hB hH S f hf hv hD hclose
  let D : ℝ := max H (2 * B / s ^ (β : ℝ))
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDfar : 2 * B / s ^ (β : ℝ) ≤ D := le_max_right _ _
  have hHnear : H ≤ D := le_max_left _ _
  have hHolderReal : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ D * (dist x y) ^ (β : ℝ) := by
    intro x hx y hy
    by_cases hxy : dist x y < s
    · exact (hclose x hx y hy hxy).trans
        (mul_le_mul_of_nonneg_right hHnear (Real.rpow_nonneg (dist_nonneg) _))
    · have hd : s ≤ dist x y := le_of_not_gt hxy
      have hsPow : 0 < s ^ (β : ℝ) := Real.rpow_pos_of_pos hs _
      have hdPow : s ^ (β : ℝ) ≤ (dist x y) ^ (β : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hs) hd (by exact_mod_cast hβ.le)
      have hratio : 1 ≤ (dist x y) ^ (β : ℝ) / s ^ (β : ℝ) :=
        (le_div_iff₀ hsPow).2 (by nlinarith)
      have hscaled : 2 * B ≤ 2 * B * ((dist x y) ^ (β : ℝ) / s ^ (β : ℝ)) := by
        exact le_mul_of_one_le_right (by positivity) hratio
      have htriangle : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 2 * B := by
        calc
          _ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hD x hx) (hD y hy)
          _ = 2 * B := by ring
      have halgebra : 2 * B * ((dist x y) ^ (β : ℝ) / s ^ (β : ℝ)) =
          (2 * B / s ^ (β : ℝ)) * (dist x y) ^ (β : ℝ) := by
        field_simp [ne_of_gt hsPow]
      calc
        _ ≤ 2 * B := htriangle
        _ ≤ 2 * B * ((dist x y) ^ (β : ℝ) / s ^ (β : ℝ)) := hscaled
        _ = (2 * B / s ^ (β : ℝ)) * (dist x y) ^ (β : ℝ) := halgebra
        _ ≤ D * (dist x y) ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right hDfar (Real.rpow_nonneg (dist_nonneg) _)
  let C : ℝ≥0 := ⟨D, hD0⟩
  have hCcoe : (C : ℝ≥0∞) = ENNReal.ofReal D := by
    calc
      (C : ℝ≥0∞) = (NNReal.mk D hD0 : ℝ≥0∞) := by
        exact congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) (Subtype.ext rfl)
      _ = ENNReal.ofReal D := (ENNReal.ofReal_eq_coe_nnreal hD0).symm
  have hHolder : HolderWith C β (fun x : S => fderiv ℝ f x) := by
    intro x y
    simp only [edist_dist, dist_eq_norm, Subtype.dist_eq, hCcoe]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by exact_mod_cast β.2),
      ← ENNReal.ofReal_mul hD0]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [dist_eq_norm] using hHolderReal x.1 x.2 y.1 y.2)
  have hsup : Section3.section3SupNorm S f ≤ ENNReal.ofReal A :=
    (section3SupNorm_le_iff S f A hA).2 hv
  have hder : Section3.section3SupNorm S (fderiv ℝ f) ≤ ENNReal.ofReal B :=
    (section3SupNorm_le_iff S (fderiv ℝ f) B hB).2 hD
  have hsemi' : eHolderNorm β (fun x : S => fderiv ℝ f x) ≤ ENNReal.ofReal D := by
    calc
      eHolderNorm β (fun x : S => fderiv ℝ f x) ≤ (C : ℝ≥0∞) := hHolder.eHolderNorm_le
      _ = ENNReal.ofReal D := hCcoe
  have hsemi : Section3.section3HolderSeminorm β S (fderiv ℝ f) ≤ ENNReal.ofReal D := by
    simpa [Section3.section3HolderSeminorm] using hsemi'
  have hsum : Section3.section3SupNorm S f +
      Section3.section3SupNorm S (fderiv ℝ f) +
      Section3.section3HolderSeminorm β S (fderiv ℝ f) ≤
      ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal D :=
    add_le_add (add_le_add hsup hder) hsemi
  have hrealSum : ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal D =
      ENNReal.ofReal (A + B + D) := by
    rw [← ENNReal.ofReal_add hA hB,
      ← ENNReal.ofReal_add (add_nonneg hA hB) hD0]
  simpa [section2C1BetaNorm, D] using hsum.trans_eq hrealSum

end PaperFormalization.Internal

end
