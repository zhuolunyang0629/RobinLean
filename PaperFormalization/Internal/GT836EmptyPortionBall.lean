module

public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperFormalization.Internal.Section2BallLipschitz
import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.WeakGradientPositivePart
import PaperFormalization.Internal.WeakGradientLinear
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientCompSmooth
import PaperFormalization.Frozen.H1Subspace

/-! # GT 8.36: the empty boundary portion on a ball

On a ball every `H¹` function satisfies the GT `zeroOnT` clause with `T = ∅`: for both signs
the positive part has the Stampacchia weak gradient, and the `H¹` density of ambient smooth
compactly supported functions on a bounded Lipschitz set (the ball, via
`section2_ball_has_lipschitz_boundary`) gives the `C¹(closure)` approximants. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology ContDiff ENNReal

namespace PaperFormalization.Internal

/-- On a bounded Lipschitz open set, an `H¹` pair `(f, g)` is the `L²` limit (values and gradients)
of ambient smooth compactly supported functions and their classical gradients. -/
theorem gt836_exists_smooth_h1_approx {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hL : Geometry.has_lipschitz_boundary Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : has_weak_gradient_on Ω f g)
    (hf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        MemLp (φ k) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        MemLp (gradient (φ k)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - f x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => gradient (φ k) x - g x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let p : h1_subspace Ω := ⟨WithLp.toLp 2 (hf.toLp _, hg.toLp _), by
    change has_weak_gradient_on Ω (hf.toLp _) (hg.toLp _)
    exact (has_weak_gradient_on_congr_ae hf.coeFn_toLp hg.coeFn_toLp).mpr hfg⟩
  obtain ⟨e, he1, -, he3⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hΩ hL
  obtain ⟨U, hUmem, hUlim⟩ := mem_closure_iff_seq_limit.mp (he3.closure_range ▸ Set.mem_univ p)
  choose ψ hψ using hUmem
  have hs : Tendsto (fun k => (U k).val.fst) atTop (𝓝 p.val.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto p.val).comp
      ((continuous_subtype_val.tendsto p).comp hUlim)
  have hgl : Tendsto (fun k => (U k).val.snd) atTop (𝓝 p.val.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto p.val).comp
      ((continuous_subtype_val.tendsto p).comp hUlim)
  have hUs (k : ℕ) : ((U k).val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] ψ k := by
    rw [← hψ k]
    exact (he1 (ψ k)).1
  have hUg (k : ℕ) : ((U k).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[μ] gradient (ψ k) := by
    rw [← hψ k]
    exact (he1 (ψ k)).2
  refine ⟨fun k => ψ k, fun k => ⟨(ψ k).contDiff, (ψ k).hasCompactSupport,
    (memLp_congr_ae (hUs k)).mp (Lp.memLp _), (memLp_congr_ae (hUg k)).mp (Lp.memLp _)⟩, ?_, ?_⟩
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hs
    refine hs.congr fun k => eLpNorm_congr_ae ?_
    exact (hUs k).sub hf.coeFn_toLp
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hgl
    refine hgl.congr fun k => eLpNorm_congr_ae ?_
    exact (hUg k).sub hg.coeFn_toLp

/-- On a ball every `H¹` function satisfies the GT `zeroOnT` clause with `T = ∅`. -/
theorem gt836_ball_empty_portion : GT836V12.gt836_ball_empty_portion_statement := by
  unfold GT836V12.gt836_ball_empty_portion_statement
  dsimp only
  intro n c ρ _ u Du hw hu hDu ε _
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball c ρ, Metric.isOpen_ball⟩
  have hw' : has_weak_gradient_on B (fun x => ε * u x) (fun x => ε • Du x) :=
    has_weak_gradient_on_smul ε hw
  have hu' : MemLp (fun x => ε * u x) 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hu.const_mul ε
  have hDu' : MemLp (fun x => ε • Du x) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hDu.const_smul ε
  have hpos := has_weak_gradient_on_max_zero hu' hDu' hw'
  have hmax : MemLp (fun x => max (ε * u x) 0) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) := hu'.pos_part
  have hh : MemLp (fun x => if 0 < ε * u x then ε • Du x else 0) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      hu'.aestronglyMeasurable.aemeasurable) hDu'
  obtain ⟨φ, hφ, hlim1, hlim2⟩ := gt836_exists_smooth_h1_approx Metric.isBounded_ball
    (section2_ball_has_lipschitz_boundary c ρ) hpos hmax hh
  refine ⟨_, hpos, hmax, hh, φ, fun k => gradient (φ k), fun k => ?_, hlim1, hlim2⟩
  have hk1 : ContDiff ℝ 1 (φ k) := (hφ k).1.of_le (by simp)
  have hgc : Continuous (gradient (φ k)) := by
    change Continuous (fun x =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (φ k) x))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hk1.continuous_fderiv one_ne_zero)
  refine ⟨(hφ k).1.continuous.continuousOn, hgc.continuousOn, ?_, ?_, Set.disjoint_empty _,
    has_weak_gradient_on_gradient_of_contDiffOn B hk1.contDiffOn, (hφ k).2.2.1, (hφ k).2.2.2⟩
  · intro x _
    have hd := (hk1.differentiable one_ne_zero x).hasFDerivAt
    rw [← toDual_gradient] at hd
    exact hd
  · exact Bornology.IsBounded.isCompact_closure
      (Metric.isBounded_ball.closure.subset fun x (hx : _ ∧ _) => hx.1)

end PaperFormalization.Internal

end
