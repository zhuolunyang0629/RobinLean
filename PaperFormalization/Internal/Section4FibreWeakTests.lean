module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Internal.Section4FibreTests
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Section 4 fibre WeakTests

The ambient directional weak-gradient identity becomes tangential and vertical
tensor-test identities after measure transport.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem fibre_inner_tangential {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (w : E (n - 1)) (g : E n) :
    inner ℝ (Q.symm (WithLp.toLp 2 (w, 0))) g = inner ℝ w (Q g).fst := by
  rw [← Q.inner_map_map]
  simp [WithLp.prod_inner_apply]

theorem fibre_inner_vertical {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (g : E n) :
    inner ℝ (Q.symm (WithLp.toLp 2 (0, 1))) g = (Q g).snd := by
  rw [← Q.inner_map_map]
  simp [WithLp.prod_inner_apply]

theorem fibreProductTest_weak_tangential {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    {V : E n → ℝ} {DV : E n → E n}
    (hw : Sobolev.has_weak_gradient_on (fibreCylinder Q B I) V DV)
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) (w : E (n - 1)) :
    (∫ p in (B : Set _) ×ˢ (I : Set _), ψ p.1 * η p.2 *
      inner ℝ w (Q (DV (Q.symm (WithLp.toLp 2 p)))).fst
      ∂((volume : Measure (E (n - 1))).prod volume)) =
    -(∫ p in (B : Set _) ×ˢ (I : Set _),
      (TestFunction.lineDerivCLM ℝ w ψ : TestFunction B ℝ ⊤) p.1 * η p.2 *
      V (Q.symm (WithLp.toLp 2 p))
      ∂((volume : Measure (E (n - 1))).prod volume)) := by
  have h := hw.2.2 (Q.symm (WithLp.toLp 2 (w, 0))) (fibreProductTest Q ψ η)
  simp_rw [fibreProductTest_tangential_deriv] at h
  rw [integral_fibreProductTest_mul] at h
  simp_rw [fibre_inner_tangential] at h
  rw [← integral_fibreProductTest_mul Q
    (TestFunction.lineDerivCLM ℝ w ψ : TestFunction B ℝ ⊤) η V]
  exact h

theorem fibreProductTest_weak_vertical {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    {V : E n → ℝ} {DV : E n → E n}
    (hw : Sobolev.has_weak_gradient_on (fibreCylinder Q B I) V DV)
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) :
    (∫ p in (B : Set _) ×ˢ (I : Set _), ψ p.1 * η p.2 *
      (Q (DV (Q.symm (WithLp.toLp 2 p)))).snd
      ∂((volume : Measure (E (n - 1))).prod volume)) =
    -(∫ p in (B : Set _) ×ˢ (I : Set _),
      ψ p.1 * (TestFunction.lineDerivCLM ℝ 1 η : TestFunction I ℝ ⊤) p.2 *
      V (Q.symm (WithLp.toLp 2 p))
      ∂((volume : Measure (E (n - 1))).prod volume)) := by
  have h := hw.2.2 (Q.symm (WithLp.toLp 2 (0, 1))) (fibreProductTest Q ψ η)
  simp_rw [fibreProductTest_vertical_deriv] at h
  rw [integral_fibreProductTest_mul] at h
  simp_rw [fibre_inner_vertical] at h
  rw [← integral_fibreProductTest_mul Q ψ
    (TestFunction.lineDerivCLM ℝ 1 η : TestFunction I ℝ ⊤) V]
  exact h

end PaperFormalization.Internal
