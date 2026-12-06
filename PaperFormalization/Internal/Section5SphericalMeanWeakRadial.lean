module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.NormNum
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Internal.WeakGradientCompSmooth
import PaperFormalization.Internal.Section5SphericalMeanRepresentative
import PaperFormalization.Internal.Section5SphericalMeanPolar
import PaperFormalization.Internal.Section5SphericalMeanRadialTest
import PaperFormalization.Internal.Section5SphericalMeanWeakRadialSupport
import PaperFormalization.Internal.Section5SphereMass

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

/-!
# Section 5 spherical mean weak radial identity
This file tests the reduced-solution equation with a compact radial function
and converts the resulting full-space identity to the one-dimensional mean.
-/

namespace PaperFormalization.Internal

private theorem tsupport_gradient_subset
    {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (gradient ψ) ⊆ tsupport ψ := by
  apply closure_minimal
  · intro x hx
    change gradient ψ x ≠ 0 at hx
    have hfd : fderiv ℝ ψ x ≠ 0 := by
      intro hfd0
      apply hx
      apply ext_inner_right ℝ
      intro w
      calc
        inner ℝ (gradient ψ x) w = fderiv ℝ ψ x w := inner_gradient_left
        _ = 0 := by rw [hfd0]; simp
        _ = inner ℝ 0 w := by simp
    exact (support_fderiv_subset ℝ) hfd
  · exact isClosed_tsupport ψ
/-- A spherical mean satisfies the compactly supported weak radial identity. -/
theorem section5_spherical_mean_weak_radial_of_calculus
    (hcalc : ∀ (d : ℕ) (hd : 1 ≤ d) (R : ℝ), 0 < R →
  ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
  ContDiffOn ℝ 2 v (Metric.ball 0 R) →
  let ν := section5SphereProbability d hd 1 zero_lt_one
  let V : ℝ → ℝ := fun r => average ν (fun θ => v (r • θ))
  ContDiffOn ℝ 2 V (Set.Ioo (-R) R) ∧ V 0 = v 0 ∧ deriv V 0 = 0 ∧
    (∀ r ∈ Set.Ioo (-R) R, V (-r) = V r) ∧
    (∀ r ∈ Set.Ioo (-R) R,
      deriv V r = average ν (fun θ => fderiv ℝ v (r • θ) θ)) ∧
    (∀ r ∈ Set.Ioo (-R) R,
      deriv (deriv V) r =
        average ν (fun θ => (fderiv ℝ (fderiv ℝ v) (r • θ) θ) θ))) :
    ∀ (d : ℕ) (hd : 1 ≤ d) (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin d) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ContDiffOn ℝ ∞ v (Metric.ball 0 R) →
  v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst →
  let V : ℝ → ℝ := fun r => average (section5SphereProbability d hd 1 zero_lt_one)
    (fun θ => v (r • θ))
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo 0 R →
    (∫ r in Set.Ioo (0 : ℝ) R,
      r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r) +
    (∫ r in Set.Ioo (0 : ℝ) R, (2 / γ) * r ^ (d - 1) * V r * η r) = 0 := by
  intro d hd R ε γ hR hε hγ B u v hsol hv hrep V η hη hηc hηs
  let E := EuclideanSpace ℝ (Fin d)
  let ν := section5SphereProbability d hd 1 zero_lt_one
  let ψ : E → ℝ := fun x => η ‖x‖
  have hgrad : gradient v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.snd :=
    section5_representative_gradient d R u v
      (hv.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hrep
  have hradialTest := section5_radial_test d R η hη hηc hηs
  rcases hradialTest with ⟨hψ, hψc, hψts, hψderiv⟩
  have hprob : IsProbabilityMeasure ν := by
    constructor
    exact (section5_sphere_mass d hd 1 zero_lt_one).2.2
  let := hprob
  have hcal := hcalc d hd R hR v
    (hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  rcases hcal with ⟨hVreg, hVzero, hVzeroDeriv, hVeven, hVderiv, hVsecond⟩
  have hgradvCont : ContinuousOn (gradient v) (Metric.ball 0 R) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  have hgradψCont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hψ.continuous_fderiv (by norm_num : (∞ : ℕ∞ω) ≠ 0))
  have hgradψts := tsupport_gradient_subset ψ
  let f₁ : E → ℝ := fun x =>
    (ε + ‖x‖ ^ 2) * inner ℝ (gradient v x) (gradient ψ x)
  let f₂ : E → ℝ := fun x => (2 / γ) * v x * ψ x
  have hf₁contOn : ContinuousOn f₁ (Metric.ball 0 R) := by
    change ContinuousOn
      (fun x => (ε + ‖x‖ ^ 2) * inner ℝ (gradient v x) (gradient ψ x)) _
    exact (continuousOn_const.add (continuous_norm.continuousOn.pow 2)).mul
      (hgradvCont.inner hgradψCont.continuousOn)
  have hf₂contOn : ContinuousOn f₂ (Metric.ball 0 R) := by
    change ContinuousOn (fun x => (2 / γ) * v x * ψ x) _
    exact (continuousOn_const.mul hv.continuousOn).mul hψ.continuous.continuousOn
  have hf₁cont : Continuous f₁ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Metric.ball 0 R
    · exact (hf₁contOn x hx).continuousAt (Metric.isOpen_ball.mem_nhds hx)
    · have hxgrad : x ∉ tsupport (gradient ψ) := fun h => hx (hψts (hgradψts h))
      have hgradZero := (notMem_tsupport_iff_eventuallyEq).mp hxgrad
      have hf₁zero : f₁ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hgradZero] with y hy
        dsimp [f₁]
        rw [hy]
        simp
      exact continuousAt_const.congr_of_eventuallyEq hf₁zero
  have hf₂cont : Continuous f₂ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Metric.ball 0 R
    · exact (hf₂contOn x hx).continuousAt (Metric.isOpen_ball.mem_nhds hx)
    · have hxψ : x ∉ tsupport ψ := fun h => hx (hψts h)
      have hψZero := (notMem_tsupport_iff_eventuallyEq).mp hxψ
      have hf₂zero : f₂ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hψZero] with y hy
        simp [f₂, hy]
      exact continuousAt_const.congr_of_eventuallyEq hf₂zero
  have hf₁support : Function.support f₁ ⊆ tsupport ψ := by
    intro x hx
    change f₁ x ≠ 0 at hx
    have hgradne : gradient ψ x ≠ 0 := by
      intro hz
      apply hx
      dsimp [f₁]
      rw [hz]
      simp
    exact hgradψts (subset_closure hgradne)
  have hf₂support : Function.support f₂ ⊆ tsupport ψ := by
    intro x hx
    change f₂ x ≠ 0 at hx
    have hψne : ψ x ≠ 0 := by
      intro hz
      apply hx
      simp [f₂, hz]
    exact subset_closure hψne
  have hf₁c : HasCompactSupport f₁ :=
    HasCompactSupport.of_support_subset_isCompact hψc hf₁support
  have hf₂c : HasCompactSupport f₂ :=
    HasCompactSupport.of_support_subset_isCompact hψc hf₂support
  have hpoint (x : E) :
      fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • gradient v x) = f₁ x := by
    have hψgrad : fderiv ℝ ψ x (gradient v x) =
        inner ℝ (gradient v x) (gradient ψ x) := by
      rw [real_inner_comm, inner_gradient_left]
    calc
      _ = (ε + ‖x‖ ^ 2) * fderiv ℝ ψ x (gradient v x) := by
        rw [map_smul]
        simp [smul_eq_mul]
      _ = f₁ x := by rw [hψgrad]
  have hF₁rad (x : E) :
      f₁ x = (ε + ‖x‖ ^ 2) * fderiv ℝ ψ x (gradient v x) := by
    rw [← hpoint x, map_smul]
    simp [smul_eq_mul]
  rcases hsol with ⟨_, _, hsolTest⟩
  have htest := hsolTest ψ hψ hψc hψts
  rcases htest with ⟨_, _, _, _, hweakRaw⟩
  have hweakOrig :
      (∫ x in Metric.ball 0 R,
        fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • u.val.snd x) ∂volume) +
      (∫ x in Metric.ball 0 R, (2 * γ⁻¹ * u.val.fst x) * ψ x ∂volume) = 0 := by
    simpa [B, one_mul, sub_zero, zero_add] using hweakRaw
  have hfirstAE :
      (fun x => fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • u.val.snd x)) =ᵐ[
        volume.restrict (Metric.ball 0 R)] f₁ := by
    filter_upwards [hgrad] with x hx
    calc
      _ = fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • gradient v x) := by rw [← hx]
      _ = f₁ x := hpoint x
  have hsecondAE :
      (fun x => (2 * γ⁻¹ * u.val.fst x) * ψ x) =ᵐ[
        volume.restrict (Metric.ball 0 R)] f₂ := by
    filter_upwards [hrep] with x hx
    simp [f₂, div_eq_mul_inv, ← hx, mul_assoc]
  have hfirstInt :
      (∫ x in Metric.ball 0 R,
        fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • u.val.snd x) ∂volume) =
      ∫ x in Metric.ball 0 R, f₁ x ∂volume := integral_congr_ae hfirstAE
  have hsecondInt :
      (∫ x in Metric.ball 0 R, (2 * γ⁻¹ * u.val.fst x) * ψ x ∂volume) =
      ∫ x in Metric.ball 0 R, f₂ x ∂volume := integral_congr_ae hsecondAE
  have hweakRep :
      (∫ x in Metric.ball 0 R, f₁ x ∂volume) +
      (∫ x in Metric.ball 0 R, f₂ x ∂volume) = 0 := by
    calc
      _ = (∫ x in Metric.ball 0 R,
            fderiv ℝ ψ x ((ε + ‖x‖ ^ 2) • u.val.snd x) ∂volume) +
          (∫ x in Metric.ball 0 R,
            (2 * γ⁻¹ * u.val.fst x) * ψ x ∂volume) := by
              rw [← hfirstInt, ← hsecondInt]
      _ = 0 := hweakOrig
  have hfirstFull :
      (∫ x in Metric.ball 0 R, f₁ x ∂volume) = ∫ x, f₁ x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hne
    change f₁ x ≠ 0 at hne
    exact hx (hψts (hf₁support hne))
  have hsecondFull :
      (∫ x in Metric.ball 0 R, f₂ x ∂volume) = ∫ x, f₂ x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hne
    change f₂ x ≠ 0 at hne
    exact hx (hψts (hf₂support hne))
  have hweakFull : (∫ x, f₁ x ∂volume) + (∫ x, f₂ x ∂volume) = 0 := by
    calc
      _ = (∫ x in Metric.ball 0 R, f₁ x ∂volume) +
          (∫ x in Metric.ball 0 R, f₂ x ∂volume) := by
            rw [← hfirstFull, ← hsecondFull]
      _ = 0 := hweakRep
  have hnorm : ∀ᵐ θ ∂ν, ‖θ‖ = 1 := by
    change ∀ᵐ θ ∂((Measure.euclideanHausdorffMeasure (d - 1)
      (Metric.sphere (0 : E) 1))⁻¹ •
        (Measure.euclideanHausdorffMeasure (d - 1)).restrict
          (Metric.sphere (0 : E) 1)), ‖θ‖ = 1
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with θ hθ
    exact mem_sphere_zero_iff_norm.mp hθ
  have hf₁ts : tsupport f₁ ⊆ Metric.ball 0 R :=
    (closure_minimal hf₁support (isClosed_tsupport ψ)).trans hψts
  have hf₂ts : tsupport f₂ ⊆ Metric.ball 0 R :=
    (closure_minimal hf₂support (isClosed_tsupport ψ)).trans hψts
  exact section5_spherical_mean_polar_radial_weak_identity
    d hd R ε γ hR v V η ν (by rfl) ψ f₁ f₂ rfl
    (by intro r; rfl) hVderiv hψderiv hF₁rad
    (by intro x; rfl)
    hf₁cont hf₁c hf₁ts hf₂cont hf₂c hf₂ts hnorm hweakFull

end PaperFormalization.Internal
