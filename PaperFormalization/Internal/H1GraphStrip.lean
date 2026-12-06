module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PaperFormalization.Internal.H1EndpointScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A smooth boundary estimate above a continuous graph

Apply the scalar endpoint inequality to each shifted vertical fiber and
integrate over the compact tangential set. Continuity of the graph and of
the ambient Fréchet derivative supplies all product integrability.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- A compact graph-strip estimate for an ambient C¹ function. The graph
needs only continuity on the tangential set, and the derivative is vertical. -/
theorem mul_integral_sq_graph_boundary_le_integral_sq_add_integral_deriv_sq
    {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContinuousOn ψ s)
    {a : ℝ} (ha : 0 < a) :
    a * (∫ y in s, (f (y, ψ y)) ^ 2 ∂volume) ≤
      2 * (∫ p in s ×ˢ Set.Icc (0 : ℝ) a,
        (f (p.1, ψ p.1 + p.2)) ^ 2
          ∂(volume.prod (volume : Measure ℝ))) +
      a ^ 2 * (∫ p in s ×ˢ Set.Icc (0 : ℝ) a,
        (deriv (fun t => f (p.1, ψ p.1 + t)) p.2) ^ 2
          ∂(volume.prod (volume : Measure ℝ))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict s
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) a)
  let S : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p => (p.1, ψ p.1 + p.2)
  let D : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p => deriv (fun t => f (p.1, ψ p.1 + t)) p.2
  have hS : ContinuousOn S (s ×ˢ Set.Icc (0 : ℝ) a) := by
    have hψfst : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ψ p.1)
        (s ×ˢ Set.Icc (0 : ℝ) a) :=
      hψ.comp' continuousOn_fst (fun _ hp => hp.1)
    exact continuousOn_fst.prodMk (hψfst.add continuousOn_snd)
  have hD_eq (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      D p = fderiv ℝ f (S p) ((0 : EuclideanSpace ℝ (Fin d)), 1) := by
    rcases p with ⟨y, t⟩
    exact ((hf.differentiable_one (y, ψ y + t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).const_add (ψ y)))).deriv
  have hD_cont : ContinuousOn D (s ×ˢ Set.Icc (0 : ℝ) a) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        fderiv ℝ f p ((0 : EuclideanSpace ℝ (Fin d)), 1)) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.comp_continuousOn' hS).congr (fun p _ => hD_eq p)
  have hboundary_cont : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin d) => (f (y, ψ y)) ^ 2) s :=
    (hf.continuous.comp_continuousOn' (continuousOn_id.prodMk hψ)).pow 2
  have hboundary : Integrable (fun y => (f (y, ψ y)) ^ 2) μ :=
    ContinuousOn.integrableOn_compact
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hs hboundary_cont
  have hF : Integrable (fun p => (f (S p)) ^ 2) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hs.prod isCompact_Icc)
      ((hf.continuous.comp_continuousOn' hS).pow 2)
  have hD : Integrable (fun p => (D p) ^ 2) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hs.prod isCompact_Icc) (hD_cont.pow 2)
  have hFi : Integrable (fun y => ∫ t, (f (S (y, t))) ^ 2 ∂ν) μ :=
    hF.integral_prod_left
  have hDi : Integrable (fun y => ∫ t, (D (y, t)) ^ 2 ∂ν) μ :=
    hD.integral_prod_left
  have hpoint (y : EuclideanSpace ℝ (Fin d)) :
      a * (f (y, ψ y)) ^ 2 ≤
        2 * (∫ t, (f (S (y, t))) ^ 2 ∂ν) +
          a ^ 2 * (∫ t, (D (y, t)) ^ 2 ∂ν) := by
    have hslice : ContDiff ℝ 1 (fun t : ℝ => f (y, ψ y + t)) :=
      hf.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
    have hendpoint :=
      mul_sq_apply_zero_le_integral_sq_add_integral_deriv_sq hslice ha
    simpa only [ν, S, D, add_zero, intervalIntegral.integral_of_le ha.le,
      ← integral_Icc_eq_integral_Ioc] using hendpoint
  have hmono :
      (∫ y, a * (f (y, ψ y)) ^ 2 ∂μ) ≤
        ∫ y, 2 * (∫ t, (f (S (y, t))) ^ 2 ∂ν) +
          a ^ 2 * (∫ t, (D (y, t)) ^ 2 ∂ν) ∂μ :=
    integral_mono (hboundary.const_mul a)
      ((hFi.const_mul 2).add (hDi.const_mul (a ^ 2))) hpoint
  rw [integral_const_mul,
    integral_add (hFi.const_mul 2) (hDi.const_mul (a ^ 2)),
    integral_const_mul, integral_const_mul] at hmono
  rw [← integral_prod (fun p => (f (S p)) ^ 2) hF,
    ← integral_prod (fun p => (D p) ^ 2) hD] at hmono
  simpa only [μ, ν, S, D, Measure.prod_restrict] using hmono

end PaperFormalization.Internal

end
