module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm

/-! # Theorem 1.2, setup core, normalized datum: homogeneity of the `C^{0,β}` norm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- The extended sup norm is positively homogeneous. -/
theorem section7_gnb_sup_norm_mul {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    section3SupNorm S (fun t => c * f t) = ENNReal.ofReal c * section3SupNorm S f := by
  unfold section3SupNorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]

/-- The extended `C^{0,β}` norm is positively homogeneous. -/
theorem section7_gnb_holder_norm_mul {d : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    section3HolderNorm β S (fun t => c * f t) = ENNReal.ofReal c * section3HolderNorm β S f := by
  unfold section3HolderNorm
  rw [section7_gnb_sup_norm_mul S f c hc, mul_add]
  congr 1
  unfold section3HolderSeminorm
  have : (fun x : S => c * f x) = c • (fun x : S => f x) := rfl
  rw [this, eHolderNorm_smul, Real.nnnorm_of_nonneg hc, ENNReal.ofReal_eq_coe_nnreal hc]

end PaperFormalization.Internal

end
