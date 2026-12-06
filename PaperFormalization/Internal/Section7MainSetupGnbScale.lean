module

public import PaperFormalization.Internal.Section7MainSetupAStatements

/-! # Theorem 1.2, setup core, normalized datum: scaling of the normalized datum

`gNew` is linear in the datum `g`: `gNew(g) = c · gNew(c⁻¹ g)` for `c ≠ 0` (coefficients and gradient are linear). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Scaling the datum by `c⁻¹` is differentiable at `0`. -/
theorem section7_gnb_scale_diff {d : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : DifferentiableAt ℝ g 0) : DifferentiableAt ℝ (fun t => c⁻¹ * g t) 0 :=
  hg.const_mul c⁻¹

/-- The gradient at `0` of the scaled datum. -/
theorem section7_gnb_gradient_scale {d : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : DifferentiableAt ℝ g 0) :
    gradient (fun t => c⁻¹ * g t) 0 = c⁻¹ • gradient g 0 := by
  have e : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, gradient f 0 =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f 0) := fun f => rfl
  rw [e, e, fderiv_const_mul hg c⁻¹, map_smul]

/-- `gNew` is linear in the datum. -/
theorem section7_gnb_gnew_scale {d : ℕ} (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hc : c ≠ 0) (i : Fin 2)
    (t : EuclideanSpace ℝ (Fin d)) :
    t7aGNew ε 1 γ hε one_pos hγ g hg h i t =
      c * t7aGNew ε 1 γ hε one_pos hγ (fun j s => c⁻¹ * g j s)
        (fun j => section7_gnb_scale_diff c (g j) (hg j)) h i t := by
  have hA : (section5AffineCoefficients ε 1 γ hε one_pos hγ (fun j s => c⁻¹ * g j s)
      (fun j => section7_gnb_scale_diff c (g j) (hg j))).1 =
      c⁻¹ * (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).1 := by
    simp only [section5AffineCoefficients]; ring
  have hN : (section5AffineCoefficients ε 1 γ hε one_pos hγ (fun j s => c⁻¹ * g j s)
      (fun j => section7_gnb_scale_diff c (g j) (hg j))).2.2 =
      c⁻¹ * (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.2 := by
    simp only [section5AffineCoefficients]; ring
  have hT : (section5AffineCoefficients ε 1 γ hε one_pos hγ (fun j s => c⁻¹ * g j s)
      (fun j => section7_gnb_scale_diff c (g j) (hg j))).2.1 =
      c⁻¹ • (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 := by
    simp only [section5AffineCoefficients]
    split_ifs
    · simp
    · rw [section7_gnb_gradient_scale c (g 0) (hg 0), section7_gnb_gradient_scale c (g 1) (hg 1),
        ← smul_add, smul_smul, smul_smul, mul_comm]
  unfold t7aGNew
  rw [hA, hN, hT]
  simp only [inner_smul_left, RCLike.conj_to_real]
  split_ifs <;> field_simp

end PaperFormalization.Internal

end
