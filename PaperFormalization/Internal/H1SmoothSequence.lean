module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperFormalization.Internal.H1SmoothApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Smooth sequences approximating whole-space H¹ pairs

An explicit sequence of normalized bump kernels with outer radius 1/(n+1)
gives smooth functions whose actual gradients converge with the functions in L².
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Every whole-space L² weak-gradient pair admits a smooth approximating
sequence, with convergence of the functions and their actual gradients in L². -/
theorem exists_contDiff_sequence_tendsto_l2_pair
    {d : ℕ}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 volume)
    (hug : has_weak_gradient_on
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) u g) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ ∞ (f n) ∧ MemLp (f n) 2 volume ∧
        MemLp (gradient (f n)) 2 volume ∧
        has_weak_gradient_on
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (f n) (gradient (f n))) ∧
      Tendsto (fun n => (eLpNorm (fun x => f n x - u x) 2 volume).toReal)
        atTop (𝓝 0) ∧
      Tendsto (fun n =>
        (eLpNorm (fun x => gradient (f n) x - g x) 2 volume).toReal)
        atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n =>
    { rIn := (1 / ((n : ℝ) + 1)) / 2
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x => ∫ y, (φ n).normed volume y * u (x - y) ∂volume
  let gₙ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n x => ∫ y, (φ n).normed volume y • g (x - y) ∂volume
  have h := smooth_convolution_weak_gradient_and_tendsto_l2 u g hug φ hφ
  have hgrad (n : ℕ) : gradient (f n) = gₙ n :=
    funext fun x => (h.1 n).2.2.2.2 x |>.gradient
  refine ⟨f, ?_, h.2.1, ?_⟩
  · intro n
    rw [hgrad]
    exact ⟨(h.1 n).1, (h.1 n).2.1, (h.1 n).2.2.1, (h.1 n).2.2.2.1⟩
  · simpa only [hgrad] using h.2.2

end PaperFormalization.Internal

end
