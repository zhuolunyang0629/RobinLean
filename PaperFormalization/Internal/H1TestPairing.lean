module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Continuous L² test pairings for the weak-gradient relation

The two restricted test integrals form a continuous functional on the
sum-of-squares product of scalar and vector L² spaces. Compactly supported
tests supply the fixed L² vectors representing the two pairings.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The literal sum of the two weak-gradient test integrals is continuous
on the L² product, without any weak-gradient assumption on its elements. -/
theorem continuous_weak_gradient_test_pairing
    {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) (φ : TestFunction Ω ℝ ⊤) :
    Continuous (fun p : WithLp 2
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
       Lp (EuclideanSpace ℝ (Fin d)) 2
         (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =>
      (∫ x, φ x * inner ℝ v (p.snd x)
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
      (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * p.fst x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let ψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
  have hχ : MemLp (fun x => φ x • v) 2 μ :=
    (φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hψ : MemLp ψ 2 μ := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  let A : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := hχ.toLp (fun x => φ x • v)
  let B : Lp ℝ 2 μ := hψ.toLp ψ
  have hvector (G : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
      inner ℝ A G = ∫ x, φ x * inner ℝ v (G x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hχ.coeFn_toLp] with x hx
    change inner ℝ ((hχ.toLp (fun x => φ x • v)) x) (G x) =
      φ x * inner ℝ v (G x)
    rw [hx, real_inner_smul_left]
  have hscalar (U : Lp ℝ 2 μ) :
      inner ℝ B U = ∫ x, ψ x * U x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    change inner ℝ ((hψ.toLp ψ) x) (U x) = ψ x * U x
    rw [hx, Real.inner_apply]
  have hcont : Continuous (fun p : WithLp 2
      (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin d)) 2 μ) =>
      inner ℝ A p.snd + inner ℝ B p.fst) :=
    ((innerSL ℝ A).continuous.comp
      (WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)).continuous).add
      ((innerSL ℝ B).continuous.comp
        (WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)).continuous)
  change Continuous (fun p : WithLp 2
    (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin d)) 2 μ) =>
    (∫ x, φ x * inner ℝ v (p.snd x) ∂μ) + (∫ x, ψ x * p.fst x ∂μ))
  exact hcont.congr (fun p => by rw [hvector, hscalar])

end PaperFormalization.Internal
