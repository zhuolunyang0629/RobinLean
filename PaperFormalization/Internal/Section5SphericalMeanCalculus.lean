module

public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5SphereIsometry
public import PaperFormalization.Internal.Section5SphereMass
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology
open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_spherical_mean_average_at_zero
    (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    let ν := section5SphereProbability d hd 1 zero_lt_one
    let V : ℝ → ℝ := fun r => average ν (fun θ => v (r • θ))
    V 0 = v 0 := by
  dsimp only
  let ν := section5SphereProbability d hd 1 zero_lt_one
  haveI : IsProbabilityMeasure ν := ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  change average ν (fun θ => v (0 • θ)) = v 0
  simp

theorem section5_spherical_mean_even
    (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    let ν := section5SphereProbability d hd 1 zero_lt_one
    let V : ℝ → ℝ := fun r => average ν (fun θ => v (r • θ))
    ∀ r : ℝ, V (-r) = V r := by
  dsimp only
  let ν := section5SphereProbability d hd 1 zero_lt_one
  haveI : IsProbabilityMeasure ν := ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  intro r
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.neg ℝ
  have hQ : MeasurePreserving Q ν ν :=
    ⟨Q.continuous.measurable, section5_sphere_isometry d hd 1 zero_lt_one Q⟩
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    Q.toHomeomorph.toMeasurableEquiv
  change average ν (fun θ => v ((-r) • θ)) = average ν (fun θ => v (r • θ))
  rw [average_eq_integral, average_eq_integral]
  calc
    (∫ θ, v ((-r) • θ) ∂ν) = ∫ θ, v (r • Q θ) ∂ν := by
      congr 1
      funext θ
      simp [Q]
    _ = ∫ θ, v (r • θ) ∂ν := by
      exact hQ.integral_comp' (f := e) (fun θ => v (r • θ))

theorem section5_deriv_eq_zero_of_even
    (f : ℝ → ℝ) (f' : ℝ)
    (heven : ∀ r : ℝ, f (-r) = f r)
    (hf : HasDerivAt f f' 0) :
    f' = 0 := by
  have hcomp : HasDerivAt (fun r : ℝ => f (-r)) (-f') 0 := by
    have hf0 : HasDerivAt f f' (-(0 : ℝ)) := by simpa using hf
    have h := HasDerivAt.comp (0 : ℝ) hf0 (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, mul_neg_one] using h
  have heq : (fun r : ℝ => f (-r)) = f := by
    funext r
    exact heven r
  have hneg : HasDerivAt f (-f') 0 :=
    hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  have hunique := hf.unique hneg
  linarith

end PaperFormalization.Internal

end
