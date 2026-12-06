module

public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.GT836ConormalCoverGlue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2NormGluing
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # TL helpers: Fin 2, clearance in the closure, balls inside an open set, gluing on a non-open set -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Two indices of `Fin 2` different from a third one coincide. -/
theorem section2_tl_fin_two {i j l : Fin 2} (hl : l ≠ i) (hj : j ≠ i) : l = j := by
  revert hl hj
  revert i j l
  decide

/-- A distance lower bound to a point passes to the closure. -/
theorem section2_tl_closure_dist {n : ℕ} {A : Set (𝔼 n)} {y : 𝔼 n} {ρ : ℝ}
    (h : ∀ x ∈ A, ρ ≤ dist x y) : ∀ x ∈ closure A, ρ ≤ dist x y := by
  have hc : IsClosed {x : 𝔼 n | ρ ≤ dist x y} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hsub : A ⊆ {x : 𝔼 n | ρ ≤ dist x y} := fun x hx => h x hx
  exact fun x hx => closure_minimal hsub hc hx

/-- A ball around a point of an open set that stays away from its frontier lies in the set. -/
theorem section2_tl_ball_subset {n : ℕ} (Ω : Set (𝔼 n)) (hΩ : IsOpen Ω) (z : 𝔼 n) (hz : z ∈ Ω)
    (t : ℝ) (ht : 0 < t) (h : ∀ y ∈ frontier Ω, t ≤ dist z y) : Metric.ball z t ⊆ Ω := by
  refine IsPreconnected.subset_of_closure_inter_subset (convex_ball z t).isPreconnected hΩ
    ⟨z, Metric.mem_ball_self ht, hz⟩ ?_
  rintro y ⟨hycl, hyB⟩
  by_contra hyΩ
  have hyf : y ∈ frontier Ω := ⟨hycl, by rwa [hΩ.interior_eq]⟩
  have := h y hyf
  rw [Metric.mem_ball, dist_comm] at hyB
  linarith

/-- Points of the closure of a set `A ⊆ Ω` that is `ρ`-clear of `∂Ω` lie in `Ω` and are
`ρ`-clear of `∂Ω`. -/
theorem section2_tl_mem_of_closure {n : ℕ} (Ω : Set (𝔼 n)) (hΩ : IsOpen Ω) (A : Set (𝔼 n))
    (hA : A ⊆ Ω) (ρ : ℝ) (hρ : 0 < ρ) (h : ∀ x ∈ A, ∀ y ∈ frontier Ω, ρ ≤ dist x y) (z : 𝔼 n)
    (hz : z ∈ closure A) : z ∈ Ω ∧ ∀ y ∈ frontier Ω, ρ ≤ dist z y := by
  have hd : ∀ y ∈ frontier Ω, ρ ≤ dist z y := fun y hy =>
    section2_tl_closure_dist (fun x hx => h x hx y hy) z hz
  refine ⟨?_, hd⟩
  by_contra hzΩ
  have hzf : z ∈ frontier Ω := ⟨closure_mono hA hz, by rwa [hΩ.interior_eq]⟩
  have := hd z hzf
  rw [dist_self] at this
  linarith

/-- A02 + A01 for a (possibly non-open) set `S` inside an open `W` carrying one `C¹`
representative `w`: local `C¹,β` patches of size `s₀` give the norm bound of `w` on `S`. -/
theorem section2_tl_glue {n : ℕ} (β : ℝ≥0) (hβ : 0 < β) (W S : Set (𝔼 n)) (hW : IsOpen W)
    (hSW : S ⊆ W) (f w : 𝔼 n → ℝ) (hwC : ContDiffOn ℝ 1 w W)
    (hwae : w =ᵐ[volume.restrict W] f) (s₀ : ℝ) (hs₀ : 0 < s₀) (K : ℝ) (hK : 0 ≤ K)
    (hpatch : ∀ x ∈ S, ∃ (O : Set (𝔼 n)) (v : 𝔼 n → ℝ), IsOpen O ∧ O ⊆ W ∧
      (∀ x' ∈ S, dist x x' < s₀ → x' ∈ O) ∧ ContDiffOn ℝ 1 v O ∧
      v =ᵐ[volume.restrict O] f ∧
      ∃ hv : ∀ z ∈ O, DifferentiableAt ℝ v z, section2C1BetaNorm β O ⟨v, hv⟩ ≤ ENNReal.ofReal K)
    (hwS : ∀ x ∈ S, DifferentiableAt ℝ w x) :
    section2C1BetaNorm β S ⟨w, hwS⟩ ≤ ENNReal.ofReal ((3 + 2 / s₀ ^ (β : ℝ)) * K) := by
  classical
  choose! O v hO hOW hcl hC hae hKb using hpatch
  have hxO : ∀ x ∈ S, x ∈ O x := fun x hx => hcl x hx x hx (by simpa using hs₀)
  have heq : ∀ x ∈ S, Set.EqOn w (v x) (O x) := by
    intro x hx
    have h1 : w =ᵐ[volume.restrict (O x)] f :=
      ae_restrict_of_ae_restrict_of_subset (hOW x hx) hwae
    exact Measure.eqOn_open_of_ae_eq (h1.trans (hae x hx).symm) (hO x hx)
      (hwC.mono (hOW x hx)).continuousOn (hC x hx).continuousOn
  have hfd : ∀ x ∈ S, ∀ z ∈ O x, fderiv ℝ w z = fderiv ℝ (v x) z := fun x hx z hz =>
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem ((hO x hx).mem_nhds hz) (heq x hx))
  have hb : ∀ x ∈ S, (∀ z ∈ O x, |v x z| ≤ K) ∧ (∀ z ∈ O x, ‖fderiv ℝ (v x) z‖ ≤ K) ∧
      ∀ z ∈ O x, ∀ z' ∈ O x,
        ‖fderiv ℝ (v x) z - fderiv ℝ (v x) z'‖ ≤ K * dist z z' ^ (β : ℝ) := by
    intro x hx
    obtain ⟨hvx, hbx⟩ := hKb x hx
    exact gt836_v10_norm_le_bounds hK hbx
  have hA := section2_all_pairs_gluing n β hβ s₀ K K K hs₀ hK hK hK S w hwS
    (fun x hx => by
      rw [heq x hx (hxO x hx), Real.norm_eq_abs]
      exact (hb x hx).1 x (hxO x hx))
    (fun x hx => by
      rw [hfd x hx x (hxO x hx)]
      exact (hb x hx).2.1 x (hxO x hx))
    (fun x hx y hy hxy => by
      have hyO : y ∈ O x := hcl x hx y hy hxy
      rw [hfd x hx x (hxO x hx), hfd x hx y hyO]
      exact (hb x hx).2.2 x (hxO x hx) y hyO)
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm : max K (2 * K / s₀ ^ (β : ℝ)) ≤ K + 2 * K / s₀ ^ (β : ℝ) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hK)
  have he : (3 + 2 / s₀ ^ (β : ℝ)) * K = 3 * K + 2 * K / s₀ ^ (β : ℝ) := by ring
  linarith

end PaperFormalization.Internal

end
