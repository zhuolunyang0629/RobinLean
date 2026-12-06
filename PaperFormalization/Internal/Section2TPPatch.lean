module

public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
public import PaperFormalization.Internal.Section2TPGlue
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Preliminary regularity: the three kinds of patches

For `x ∈ S = U \ G` (`U = Ω \ closure A`, `G` the excluded gap patch), with gluing scale `s₁/4`
(`s₁ ≤ 1/8` the outer Dirichlet radius): if `x` is `1/8`-close to `A`, the local regularity set `S_TL` (which contains
every point of `S` that is `1/4`-close to `A`); else if `x` is `s₁/2`-close to `∂Ω`, an outer Dirichlet patch
`U ∩ B(a, s₁)` at a frontier point `a`; else the interior-estimate ball `B(x, s₁/4)` (with `B(x, s₁/2) ⊆ U`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The preliminary regularity patches (pointwise form, for one `C¹` representative `w` on `U`). -/
theorem section2_tp_patch {n : ℕ} (β : ℝ≥0) (Ω A G STL : Set (𝔼 n)) (hΩ : IsOpen Ω)
    (f w : 𝔼 n → ℝ) (hwC : ContDiffOn ℝ 1 w (Ω \ closure A))
    (hwae : w =ᵐ[volume.restrict (Ω \ closure A)] f) (s₁ K : ℝ) (hs₁ : 0 < s₁)
    (hs₁8 : s₁ ≤ 1 / 8) (hK : 0 ≤ K)
    (hSTL : ∀ y ∈ (Ω \ closure A) \ G, Metric.infDist y A < 1 / 4 → y ∈ STL)
    (hTL : (∀ z ∈ STL, |w z| ≤ K) ∧ (∀ z ∈ STL, ‖fderiv ℝ w z‖ ≤ K) ∧
      ∀ z ∈ STL, ∀ z' ∈ STL, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K * dist z z' ^ (β : ℝ))
    (hout : ∀ a ∈ frontier Ω, ∃ (v : 𝔼 n → ℝ)
      (hv : ∀ x ∈ (Ω \ closure A) ∩ Metric.ball a s₁, DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v ((Ω \ closure A) ∩ Metric.ball a s₁) ∧
      v =ᵐ[volume.restrict ((Ω \ closure A) ∩ Metric.ball a s₁)] f ∧
      section2C1BetaNorm β ((Ω \ closure A) ∩ Metric.ball a s₁) ⟨v, hv⟩ ≤ ENNReal.ofReal K)
    (hin : ∀ (x : 𝔼 n), Metric.ball x (2 * (s₁ / 4)) ⊆ Ω \ closure A → ∃ (v : 𝔼 n → ℝ)
      (hv : ∀ y ∈ Metric.ball x (s₁ / 4), DifferentiableAt ℝ v y),
      ContDiffOn ℝ 1 v (Metric.ball x (s₁ / 4)) ∧
      v =ᵐ[volume.restrict (Metric.ball x (s₁ / 4))] f ∧
      section2C1BetaNorm β (Metric.ball x (s₁ / 4)) ⟨v, hv⟩ ≤ ENNReal.ofReal K) :
    ∀ x ∈ (Ω \ closure A) \ G, ∃ P : Set (𝔼 n),
      (∀ y ∈ (Ω \ closure A) \ G, dist x y < s₁ / 4 → y ∈ P) ∧
      (∀ z ∈ P, |w z| ≤ K) ∧ (∀ z ∈ P, ‖fderiv ℝ w z‖ ≤ K) ∧
      ∀ z ∈ P, ∀ z' ∈ P, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K * dist z z' ^ (β : ℝ) := by
  have hUo : IsOpen (Ω \ closure A) := hΩ.sdiff isClosed_closure
  intro x hx
  by_cases hnear : ∃ p ∈ A, dist x p < 1 / 8
  · obtain ⟨p, hp, hxp⟩ := hnear
    refine ⟨STL, fun y hy hxy => hSTL y hy ?_, hTL⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := y) hp
    have h2 := dist_triangle y x p
    rw [dist_comm y x] at h2
    linarith
  simp only [not_exists, not_and, not_lt] at hnear
  by_cases hbd : ∃ a ∈ frontier Ω, dist x a < s₁ / 2
  · obtain ⟨a, ha, hxa⟩ := hbd
    have hoa := hout a ha
    obtain ⟨v, hv, hvC, hvae, hvb⟩ := hoa
    refine ⟨(Ω \ closure A) ∩ Metric.ball a s₁, fun y hy hxy => ⟨hy.1, ?_⟩,
      section2_tp_patch_of_open β _ _ (hUo.inter Metric.isOpen_ball) Set.inter_subset_left f w v
        hwC hwae hvC hvae hv K hK hvb⟩
    rw [Metric.mem_ball]
    have h2 := dist_triangle y x a
    rw [dist_comm y x] at h2
    linarith
  simp only [not_exists, not_and, not_lt] at hbd
  have hxU : x ∈ Ω \ closure A := hx.1
  have hballΩ : Metric.ball x (s₁ / 2) ⊆ Ω :=
    section2_tl_ball_subset Ω hΩ x hxU.1 (s₁ / 2) (by positivity) hbd
  have hcl : ∀ p ∈ closure A, 1 / 8 ≤ dist p x :=
    section2_tl_closure_dist fun p hp => by rw [dist_comm]; exact hnear p hp
  have hsub : Metric.ball x (2 * (s₁ / 4)) ⊆ Ω \ closure A := by
    intro y hy
    have hy' : y ∈ Metric.ball x (s₁ / 2) := by
      rw [Metric.mem_ball] at hy ⊢
      linarith
    refine ⟨hballΩ hy', fun hyA => ?_⟩
    have h1 := hcl y hyA
    rw [Metric.mem_ball] at hy'
    linarith
  have hix := hin x hsub
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := hix
  have hsub' : Metric.ball x (s₁ / 4) ⊆ Ω \ closure A :=
    (Metric.ball_subset_ball (by linarith)).trans hsub
  refine ⟨Metric.ball x (s₁ / 4), fun y _ hxy => ?_,
    section2_tp_patch_of_open β _ _ Metric.isOpen_ball hsub' f w v hwC hwae hvC hvae hv K hK hvb⟩
  rw [Metric.mem_ball, dist_comm]
  exact hxy

end PaperFormalization.Internal

end
