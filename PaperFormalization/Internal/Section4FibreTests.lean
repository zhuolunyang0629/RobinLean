module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Section 4 fibre Tests

Smooth tensor tests in orthonormal cylinder coordinates. Tangential derivatives
leave the vertical factor unchanged; vertical derivatives differentiate only
that factor.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

noncomputable def fibreChart {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) : E n ≃L[ℝ] E (n - 1) × ℝ :=
  Q.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

noncomputable def fibreCylinder {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (B : Opens (E (n - 1))) (I : Opens ℝ) : Opens (E n) :=
  ⟨(fibreChart Q) ⁻¹' ((B : Set _) ×ˢ (I : Set _)),
    (B.isOpen.prod I.isOpen).preimage (fibreChart Q).continuous⟩

theorem tsupport_tensor_subset {n : ℕ}
    (ψ : E (n - 1) → ℝ) (η : ℝ → ℝ) :
    tsupport (fun x : E (n - 1) × ℝ => ψ x.1 * η x.2) ⊆
      tsupport ψ ×ˢ tsupport η := by
  apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport η))
  intro x hx
  exact ⟨subset_tsupport ψ (left_ne_zero_of_mul hx),
    subset_tsupport η (right_ne_zero_of_mul hx)⟩

noncomputable def fibreProductTest {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) :
    TestFunction (fibreCylinder Q B I) ℝ ⊤ where
  toFun y := ψ (Q y).fst * η (Q y).snd
  contDiff' := by
    exact (ψ.contDiff.comp ((WithLp.fstL 2 ℝ _ _).contDiff.comp
      Q.toContinuousLinearEquiv.contDiff)).mul
      (η.contDiff.comp ((WithLp.sndL 2 ℝ _ _).contDiff.comp
      Q.toContinuousLinearEquiv.contDiff))
  hasCompactSupport' := by
    have h : HasCompactSupport (fun x : E (n - 1) × ℝ => ψ x.1 * η x.2) :=
      (ψ.hasCompactSupport.prod η.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_tensor_subset ψ η)
    exact h.comp_homeomorph (fibreChart Q).toHomeomorph
  tsupport_subset' := by
    have h := tsupport_comp_subset_preimage
      (fun x : E (n - 1) × ℝ => ψ x.1 * η x.2) (fibreChart Q).continuous
    exact h.trans (preimage_mono ((tsupport_tensor_subset ψ η).trans
      (prod_mono ψ.tsupport_subset η.tsupport_subset)))

@[simp] theorem fibreProductTest_apply {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) (y : E n) :
    fibreProductTest Q ψ η y = ψ (Q y).fst * η (Q y).snd := rfl

theorem fibreProductTest_tangential_deriv {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤)
    (w : E (n - 1)) (y : E n) :
    (TestFunction.lineDerivCLM ℝ (Q.symm (WithLp.toLp 2 (w, 0)))
      (fibreProductTest Q ψ η) : TestFunction (fibreCylinder Q B I) ℝ ⊤) y =
      (TestFunction.lineDerivCLM ℝ w ψ : TestFunction B ℝ ⊤) (Q y).fst *
        η (Q y).snd := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [ψ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv]
  let A := (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hψ := (ψ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y A.hasFDerivAt
  have hη := (η.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y C.hasFDerivAt
  change lineDeriv ℝ ((ψ ∘ A) * (η ∘ C)) y _ = _
  rw [(hψ.mul hη).differentiableAt.lineDeriv_eq_fderiv, (hψ.mul hη).fderiv]
  simp [A, C, mul_comm]

theorem fibreProductTest_vertical_deriv {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) (y : E n) :
    (TestFunction.lineDerivCLM ℝ (Q.symm (WithLp.toLp 2 (0, 1)))
      (fibreProductTest Q ψ η) : TestFunction (fibreCylinder Q B I) ℝ ⊤) y =
      ψ (Q y).fst *
        (TestFunction.lineDerivCLM ℝ 1 η : TestFunction I ℝ ⊤) (Q y).snd := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [η.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv]
  let A := (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hψ := (ψ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y A.hasFDerivAt
  have hη := (η.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y C.hasFDerivAt
  change lineDeriv ℝ ((ψ ∘ A) * (η ∘ C)) y _ = _
  rw [(hψ.mul hη).differentiableAt.lineDeriv_eq_fderiv, (hψ.mul hη).fderiv]
  simp [A, C]

theorem integral_fibreProductTest_mul {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {B : Opens (E (n - 1))} {I : Opens ℝ}
    (ψ : TestFunction B ℝ ⊤) (η : TestFunction I ℝ ⊤) (F : E n → ℝ) :
    (∫ y, fibreProductTest Q ψ η y * F y) =
      ∫ p in (B : Set _) ×ˢ (I : Set _),
        ψ p.1 * η p.2 * F (Q.symm (WithLp.toLp 2 p))
        ∂((volume : Measure (E (n - 1))).prod volume) := by
  let φ := fibreProductTest Q ψ η
  have hs : (fibreCoordinateEquiv Q) ⁻¹' ((B : Set _) ×ˢ (I : Set _)) =
      (fibreCylinder Q B I : Set _) := rfl
  calc
    _ = ∫ y in (fibreCoordinateEquiv Q) ⁻¹' ((B : Set _) ×ˢ (I : Set _)),
        φ y * F y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [hs] at hy
      simp only [φ.zero_on_compl hy, Pi.zero_apply, zero_mul]
    _ = _ := by
      convert integral_fibreCoordinateEquiv Q
        (s := (B : Set _) ×ˢ (I : Set _))
        (fun p => ψ p.1 * η p.2 * F (Q.symm (WithLp.toLp 2 p))) using 1
      congr 1
      funext y
      simp [φ, fibreCoordinateEquiv]

end PaperFormalization.Internal
