module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.DongLiLipschitzDomain
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Constructions

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

/-- Uniform Taylor error at an arbitrary centre inside a C¹,β graph chart. -/
theorem dongli_c1beta_taylor_remainder {d : ℕ} (β C : ℝ≥0) {ρ : ℝ}
    {f : dongli_E (d - 1) → ℝ}
    (hD : ∀ a ∈ Metric.ball 0 ρ, DifferentiableAt ℝ f a)
    (hH : HolderWith C β
      (fun a : Metric.ball (0 : dongli_E (d - 1)) ρ => fderiv ℝ f a))
    (p a : dongli_E (d - 1)) (hpa : ‖a - p‖ + ‖p‖ < ρ) :
    |f a - f p - (fderiv ℝ f p) (a - p)| ≤
      (C : ℝ) * ‖a - p‖ ^ (1 + (β : ℝ)) := by
  let D := fderiv ℝ f p
  let g : dongli_E (d - 1) → ℝ := fun q => f q - f p - D (q - p)
  have hsub : Metric.closedBall p ‖a - p‖ ⊆ Metric.ball (0 : dongli_E (d - 1)) ρ := by
    intro q hq
    have hn : ‖q - p‖ ≤ ‖a - p‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
    have hq0 : ‖q‖ ≤ ‖a - p‖ + ‖p‖ := by
      linarith only [norm_le_norm_sub_add q p, hn]
    simpa only [Metric.mem_ball, dist_zero_right] using hq0.trans_lt hpa
  have hp : p ∈ Metric.closedBall p ‖a - p‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hderiv : ∀ q ∈ Metric.closedBall p ‖a - p‖,
      HasFDerivWithinAt g (fderiv ℝ f q - D) (Metric.closedBall p ‖a - p‖) q := by
    intro q hq
    have hl : HasFDerivAt (fun z => D (z - p)) D q := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        D.hasFDerivAt.comp q (hasFDerivAt_sub_const p)
    exact (((hD q (hsub hq)).hasFDerivAt.sub_const (f p)).sub hl).hasFDerivWithinAt
  have hbound : ∀ q ∈ Metric.closedBall p ‖a - p‖,
      ‖fderiv ℝ f q - D‖ ≤ (C : ℝ) * ‖a - p‖ ^ (β : ℝ) := by
    intro q hq
    have hh := hH.dist_le_of_le (x := ⟨q, hsub hq⟩) (y := ⟨p, hsub hp⟩)
      (show dist (⟨q, hsub hq⟩ : Metric.ball (0 : dongli_E (d - 1)) ρ) ⟨p, hsub hp⟩ ≤ ‖a - p‖ by
        simpa only [Subtype.dist_eq, Metric.mem_closedBall] using hq)
    simpa only [dist_eq_norm] using hh
  have hmv := (convex_closedBall p ‖a - p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound hp
    (show a ∈ Metric.closedBall p ‖a - p‖ by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl])
  simp only [g, sub_self, map_zero, sub_zero, Real.norm_eq_abs] at hmv
  calc
    |f a - f p - (fderiv ℝ f p) (a - p)| ≤ (C : ℝ) * ‖a - p‖ ^ (β : ℝ) * ‖a - p‖ := hmv
    _ = (C : ℝ) * ‖a - p‖ ^ (1 + (β : ℝ)) := by
      rw [Real.rpow_add' (norm_nonneg _) (by positivity : (1 : ℝ) + (β : ℝ) ≠ 0), Real.rpow_one]
      ring

/-- A boundary point in a graph neighbourhood lies on the graph. -/
theorem dongli_c1beta_boundary_graph_eq {d : ℕ} (Ω : dongli_O d)
    (b x : dongli_E d) (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d)
    (ψ : dongli_E (d - 1) → ℝ) (hψ : Continuous ψ) (r : ℝ)
    (hx : x ∈ frontier (Ω : Set (dongli_E d))) (hxb : x ∈ Metric.ball b r)
    (hchart : ∀ z ∈ Metric.ball b r,
      (z ∈ (Ω : Set (dongli_E d)) ↔ ψ (Q (z - b)).ofLp.1 < (Q (z - b)).ofLp.2)) :
    ψ (Q (x - b)).ofLp.1 = (Q (x - b)).ofLp.2 := by
  let S : Set (dongli_E d) := {z | ψ (Q (z - b)).ofLp.1 < (Q (z - b)).ofLp.2}
  have heq : (Ω : Set (dongli_E d)) ∩ Metric.ball b r = S ∩ Metric.ball b r := by
    ext z
    constructor
    · intro hz
      exact ⟨(hchart z hz.2).1 hz.1, hz.2⟩
    · intro hz
      exact ⟨(hchart z hz.2).2 hz.1, hz.2⟩
  have hxf : x ∈ frontier S := by
    have hi : x ∈ frontier (Ω : Set (dongli_E d)) ∩ Metric.ball b r := ⟨hx, hxb⟩
    rw [← frontier_inter_open_inter Metric.isOpen_ball, heq,
      frontier_inter_open_inter Metric.isOpen_ball] at hi
    exact hi.1
  have hleft : Continuous (fun z : dongli_E d => ψ (Q (z - b)).ofLp.1) :=
    hψ.comp (by fun_prop)
  have hright : Continuous (fun z : dongli_E d => (Q (z - b)).ofLp.2) := by fun_prop
  exact frontier_lt_subset_eq hleft hright hxf
end PaperFormalization.Internal

end
