module

public import PaperFormalization.Internal.GT836NormalLiftAveraging
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Zero means and finite weighted derivative moments -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- Compact C¹ kernels have an integrable derivative with zero integral.
This is a genuine integral identity, obtained by differentiating convolution
against the constant function one. -/
theorem gt836_kernel_derivative_integral
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    Integrable (fderiv ℝ f) ∧ (∫ z, fderiv ℝ f z) = 0 := by
  have hi : Integrable (fderiv ℝ f) :=
    (hf.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  refine ⟨hi, ?_⟩
  let L : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL (v : F) : L v 1 = v := by
    change (1 : ℝ) • v = v
    exact one_smul _ _
  have hpre (A : EuclideanSpace ℝ (Fin d) →L[ℝ] F) :
      (L.precompL (EuclideanSpace ℝ (Fin d))) A 1 = A := by
    ext v
    change (1 : ℝ) • A v = A v
    exact one_smul _ _
  have hconv : (f ⋆[L, volume] (fun _ => (1 : ℝ))) = fun _ => ∫ z, f z := by
    funext x
    change (∫ z, L (f z) 1) = ∫ z, f z
    simp only [hL]
  have hd := hc.hasFDerivAt_convolution_left L hf
    (continuous_const.locallyIntegrable : LocallyIntegrable
      (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) volume) 0
  rw [hconv] at hd
  have heq := hd.unique (hasFDerivAt_const (∫ z, f z) (0 : EuclideanSpace ℝ (Fin d)))
  simpa only [convolution_def, hpre] using heq

end PaperFormalization.Internal

end
