module

public import PaperFormalization.Internal.Section5SphericalMeanCalculus
public import PaperFormalization.Internal.Section5SphericalMeanCalculusDeriv
public import PaperFormalization.Internal.Section5SphericalMeanCalculusContinuity
public import PaperFormalization.Internal.Section5SphericalMeanCalculusSecond
public import PaperFormalization.Internal.Section5SphericalMeanCalculusSecondContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_spherical_mean_calculus :
  ∀ (d : ℕ) (hd : 1 ≤ d) (R : ℝ), 0 < R →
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
        average ν (fun θ => (fderiv ℝ (fderiv ℝ v) (r • θ) θ) θ)) := by
  intro d hd R hR v hv
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := section5SphereProbability d hd 1 zero_lt_one
  let V : ℝ → ℝ := fun r => average ν (fun θ => v (r • θ))
  change ContDiffOn ℝ 2 V (Ioo (-R) R) ∧ V 0 = v 0 ∧ deriv V 0 = 0 ∧
    (∀ r ∈ Ioo (-R) R, V (-r) = V r) ∧
    (∀ r ∈ Ioo (-R) R, deriv V r = average ν (fun θ => fderiv ℝ v (r • θ) θ)) ∧
    (∀ r ∈ Ioo (-R) R,
      deriv (deriv V) r = average ν (fun θ => fderiv ℝ (fderiv ℝ v) (r • θ) θ θ))
  let G : ℝ → ℝ := fun r => average ν (fun θ => fderiv ℝ v (r • θ) θ)
  let H : ℝ → ℝ := fun r => average ν (fun θ => fderiv ℝ (fderiv ℝ v) (r • θ) θ θ)
  have hzero : V 0 = v 0 := by
    simpa [ν, V] using section5_spherical_mean_average_at_zero d hd v
  have hEvenAll : ∀ r : ℝ, V (-r) = V r := by
    simpa [ν, V] using section5_spherical_mean_even d hd v
  have hFirstAt (r : ℝ) (hr : r ∈ Ioo (-R) R) : HasDerivAt V (G r) r := by
    simpa [ν, V, G] using section5_spherical_mean_hasDerivAt d hd R v hv r hr
  have hGcont : ContinuousOn G (Ioo (-R) R) := by
    simpa [ν, G] using section5_spherical_mean_derivative_continuousOn d hd R v hv
  have hSecondAt (r : ℝ) (hr : r ∈ Ioo (-R) R) : HasDerivAt G (H r) r := by
    simpa [ν, G, H] using section5_spherical_mean_second_hasDerivAt d hd R v hv r hr
  have hHcont : ContinuousOn H (Ioo (-R) R) := by
    simpa [ν, H] using section5_spherical_mean_second_continuousOn d hd R v hv
  have hVone : ContDiffOn ℝ 1 V (Ioo (-R) R) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      exact (hFirstAt r hr).differentiableAt.differentiableWithinAt
    · intro h
      simp at h
    · rw [contDiffOn_zero]
      exact hGcont.congr (fun r hr => (hFirstAt r hr).deriv)
  have hVdiff : DifferentiableOn ℝ V (Ioo (-R) R) :=
    hVone.differentiableOn (by norm_num)
  have hGdiff : DifferentiableOn ℝ G (Ioo (-R) R) := by
    intro r hr
    exact (hSecondAt r hr).differentiableAt.differentiableWithinAt
  have hDerivGcont : ContinuousOn (deriv G) (Ioo (-R) R) :=
    hHcont.congr (fun r hr => (hSecondAt r hr).deriv)
  have hGone : ContDiffOn ℝ 1 G (Ioo (-R) R) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hGdiff, ?_, ?_⟩
    · intro h
      simp at h
    · rw [contDiffOn_zero]
      exact hDerivGcont
  have hDerivVone : ContDiffOn ℝ 1 (deriv V) (Ioo (-R) R) :=
    hGone.congr (fun r hr => (hFirstAt r hr).deriv)
  have hVC2 : ContDiffOn ℝ 2 V (Ioo (-R) R) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hVdiff, ?_, hDerivVone⟩
    · intro h
      simp at h
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hVhasDeriv0 : HasDerivAt V (G 0) 0 := hFirstAt 0 h0
  have hGzero : G 0 = 0 := section5_deriv_eq_zero_of_even V (G 0) hEvenAll hVhasDeriv0
  have hVderiv0 : deriv V 0 = 0 := by
    rw [(hFirstAt 0 h0).deriv]
    exact hGzero
  refine ⟨hVC2, hzero, hVderiv0, ?_, ?_, ?_⟩
  · intro r hr
    exact hEvenAll r
  · intro r hr
    exact (hFirstAt r hr).deriv
  · intro r hr
    have hpath : (fun t : ℝ => deriv V t) =ᶠ[𝓝 r] G := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact (hFirstAt t ht).deriv
    exact ((hSecondAt r hr).congr_of_eventuallyEq hpath).deriv

end PaperFormalization.Internal

end
