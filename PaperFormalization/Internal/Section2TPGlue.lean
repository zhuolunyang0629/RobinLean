module

public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.Section2NormGluing
public import PaperFormalization.Internal.GT836ConormalCoverGlue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Preliminary regularity: gluing with pointwise patches

A01 (`section2_all_pairs_gluing`) for one representative `w` on a (possibly non-open) set `S` from
pointwise patch bounds: every point of `S` has a set `P` containing the points of `S` at distance
`< s₀` on which `w` has value, derivative and Hölder bounds `K`. An open-set `C¹,β` patch of a
representative that agrees a.e. with `w` gives such pointwise bounds (A02-type identification). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- A01 from pointwise patches. -/
theorem section2_tp_glue {n : ℕ} (β : ℝ≥0) (hβ : 0 < β) (S : Set (𝔼 n)) (w : 𝔼 n → ℝ)
    (hwS : ∀ x ∈ S, DifferentiableAt ℝ w x) (s₀ K : ℝ) (hs₀ : 0 < s₀) (hK : 0 ≤ K)
    (hpatch : ∀ x ∈ S, ∃ P : Set (𝔼 n), (∀ y ∈ S, dist x y < s₀ → y ∈ P) ∧
      (∀ z ∈ P, |w z| ≤ K) ∧ (∀ z ∈ P, ‖fderiv ℝ w z‖ ≤ K) ∧
      ∀ z ∈ P, ∀ z' ∈ P, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K * dist z z' ^ (β : ℝ)) :
    section2C1BetaNorm β S ⟨w, hwS⟩ ≤ ENNReal.ofReal ((3 + 2 / s₀ ^ (β : ℝ)) * K) := by
  classical
  choose! P hcl hb0 hb1 hb2 using hpatch
  have hxP : ∀ x ∈ S, x ∈ P x := fun x hx => hcl x hx x hx (by simpa using hs₀)
  have hA := section2_all_pairs_gluing n β hβ s₀ K K K hs₀ hK hK hK S w hwS
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb0 x hx x (hxP x hx))
    (fun x hx => hb1 x hx x (hxP x hx))
    (fun x hx y hy hxy => hb2 x hx x (hxP x hx) y (hcl x hx y hy hxy))
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm : max K (2 * K / s₀ ^ (β : ℝ)) ≤ K + 2 * K / s₀ ^ (β : ℝ) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hK)
  have he : (3 + 2 / s₀ ^ (β : ℝ)) * K = 3 * K + 2 * K / s₀ ^ (β : ℝ) := by ring
  linarith

/-- An open `C¹,β` patch of a representative `v` of `f` bounds every `C¹` representative `w` of
`f` on an open `W ⊇ O` pointwise on `O`. -/
theorem section2_tp_patch_of_open {n : ℕ} (β : ℝ≥0) (W O : Set (𝔼 n)) (hO : IsOpen O)
    (hOW : O ⊆ W) (f w v : 𝔼 n → ℝ) (hwC : ContDiffOn ℝ 1 w W)
    (hwae : w =ᵐ[volume.restrict W] f) (hvC : ContDiffOn ℝ 1 v O)
    (hvae : v =ᵐ[volume.restrict O] f) (hv : ∀ z ∈ O, DifferentiableAt ℝ v z) (K : ℝ)
    (hK : 0 ≤ K) (hb : section2C1BetaNorm β O ⟨v, hv⟩ ≤ ENNReal.ofReal K) :
    (∀ z ∈ O, |w z| ≤ K) ∧ (∀ z ∈ O, ‖fderiv ℝ w z‖ ≤ K) ∧
      ∀ z ∈ O, ∀ z' ∈ O, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K * dist z z' ^ (β : ℝ) := by
  have h1 : w =ᵐ[volume.restrict O] f := ae_restrict_of_ae_restrict_of_subset hOW hwae
  have heq : Set.EqOn w v O := Measure.eqOn_open_of_ae_eq (h1.trans hvae.symm) hO
    (hwC.mono hOW).continuousOn hvC.continuousOn
  have hfd : ∀ z ∈ O, fderiv ℝ w z = fderiv ℝ v z := fun z hz =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hz) heq)
  obtain ⟨hb0, hb1, hb2⟩ := gt836_v10_norm_le_bounds hK hb
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' => ?_⟩
  · rw [heq hz]
    exact hb0 z hz
  · rw [hfd z hz]
    exact hb1 z hz
  · rw [hfd z hz, hfd z' hz']
    exact hb2 z hz z' hz'

/-- Pointwise bounds are monotone in the constant. -/
theorem section2_tp_bounds_mono {n : ℕ} (β : ℝ≥0) (P : Set (𝔼 n)) (w : 𝔼 n → ℝ) {K K' : ℝ}
    (hKK : K ≤ K')
    (h : (∀ z ∈ P, |w z| ≤ K) ∧ (∀ z ∈ P, ‖fderiv ℝ w z‖ ≤ K) ∧
      ∀ z ∈ P, ∀ z' ∈ P, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K * dist z z' ^ (β : ℝ)) :
    (∀ z ∈ P, |w z| ≤ K') ∧ (∀ z ∈ P, ‖fderiv ℝ w z‖ ≤ K') ∧
      ∀ z ∈ P, ∀ z' ∈ P, ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K' * dist z z' ^ (β : ℝ) :=
  ⟨fun z hz => (h.1 z hz).trans hKK, fun z hz => (h.2.1 z hz).trans hKK,
    fun z hz z' hz' => (h.2.2 z hz z' hz').trans
      (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg dist_nonneg _))⟩

end PaperFormalization.Internal

end
