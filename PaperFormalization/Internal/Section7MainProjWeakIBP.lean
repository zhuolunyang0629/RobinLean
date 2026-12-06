module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # Weak integration by parts against smooth compactly supported multipliers

For `f` with weak gradient `g` on `Ω` and `χ ∈ C_c^∞(Ω)`:
`∫ χ ⟪w, g⟫ = −∫ (∂_w χ) f` (directional) and `∫ χ ⟪x, g⟫ = −∫ (⟪∇χ, x⟫ + d χ) f` (radial field). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff
open PaperFormalization.Sobolev
namespace PaperFormalization.Internal

theorem section7_proj_weak_ibp {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : has_weak_gradient_on Ω f g)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => χ x * inner ℝ w (g x)) ∧ Integrable (fun x => fderiv ℝ χ x w * f x) ∧
    ∫ x, χ x * inner ℝ w (g x) = -∫ x, fderiv ℝ χ x w * f x := by
  let χt : TestFunction Ω ℝ ⊤ := ⟨χ, hχ, hcχ, hsχ⟩
  have hderiv (x : EuclideanSpace ℝ (Fin d)) :
      (TestFunction.lineDerivCLM ℝ w χt : TestFunction Ω ℝ ⊤) x = fderiv ℝ χ x w := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le χt le_top]
    rfl
  have hint := integrable_test_products_of_has_weak_gradient_on hfg w χt
  have hid := hfg.2.2 w χt
  simp only [hderiv] at hint hid
  exact ⟨hint.1, hint.2, hid⟩

theorem section7_proj_weak_ibp_radial {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : has_weak_gradient_on Ω f g)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x => χ x * inner ℝ x (g x)) ∧
    Integrable (fun x => (fderiv ℝ χ x x + (d : ℝ) * χ x) * f x) ∧
    ∫ x, χ x * inner ℝ x (g x) = -∫ x, (fderiv ℝ χ x x + (d : ℝ) * χ x) * f x := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j => EuclideanSpace.single j (1 : ℝ)
  let χj : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x => χ x * x j
  have hcoord (j : Fin d) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  have hχj (j : Fin d) : ContDiff ℝ ∞ (χj j) := hχ.mul (hcoord j)
  have hcχj (j : Fin d) : HasCompactSupport (χj j) := hcχ.mul_right
  have hsχj (j : Fin d) : tsupport (χj j) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (tsupport_mul_subset_left).trans hsχ
  have hdχ : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hfd (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (χj j) x (e j) = fderiv ℝ χ x (e j) * x j + χ x := by
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => χ y * y j)
        (χ x • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) + x j • fderiv ℝ χ x) x :=
      (hdχ x).hasFDerivAt.mul hc
    change fderiv ℝ (fun y => χ y * y j) x (e j) = _
    rw [h.fderiv]
    simp [e]
    ring
  have hparts (j : Fin d) := section7_proj_weak_ibp hfg (hχj j) (hcχj j) (hsχj j) (e j)
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      χ x * inner ℝ x (g x) = ∑ j, χj j x * inner ℝ (e j) (g x) := by
    simp only [χj, e, EuclideanSpace.inner_single_left, PiLp.inner_apply]
    simp [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexp (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ χ x x = ∑ j, fderiv ℝ χ x (e j) * x j := by
    have hx : x = ∑ j, x j • e j := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
      simpa [e] using this.symm
    have h2 : (fderiv ℝ χ x) x = (fderiv ℝ χ x) (∑ j, x j • e j) := congrArg _ hx
    rw [h2, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hrhs (x : EuclideanSpace ℝ (Fin d)) :
      (fderiv ℝ χ x x + (d : ℝ) * χ x) * f x = ∑ j, fderiv ℝ (χj j) x (e j) * f x := by
    simp only [hfd, hexp]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib]
    simp
  have hI1 : Integrable (fun x => χ x * inner ℝ x (g x)) := by
    simp only [hinner]
    exact integrable_finsetSum _ (fun j _ => (hparts j).1)
  have hI2 : Integrable (fun x => (fderiv ℝ χ x x + (d : ℝ) * χ x) * f x) := by
    simp only [hrhs]
    exact integrable_finsetSum _ (fun j _ => (hparts j).2.1)
  refine ⟨hI1, hI2, ?_⟩
  calc
    (∫ x, χ x * inner ℝ x (g x)) = ∫ x, ∑ j, χj j x * inner ℝ (e j) (g x) := by
      simp only [hinner]
    _ = ∑ j, ∫ x, χj j x * inner ℝ (e j) (g x) :=
      integral_finsetSum _ (fun j _ => (hparts j).1)
    _ = ∑ j, -∫ x, fderiv ℝ (χj j) x (e j) * f x :=
      Finset.sum_congr rfl (fun j _ => (hparts j).2.2)
    _ = -∫ x, ∑ j, fderiv ℝ (χj j) x (e j) * f x := by
      rw [integral_finsetSum _ (fun j _ => (hparts j).2.1), Finset.sum_neg_distrib]
    _ = -∫ x, (fderiv ℝ χ x x + (d : ℝ) * χ x) * f x := by
      simp only [hrhs]

end PaperFormalization.Internal

end
