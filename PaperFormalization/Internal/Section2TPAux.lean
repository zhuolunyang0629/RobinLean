module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

/-! # Preliminary regularity helpers: geometry near the outer boundary

The inclusions stay `ρ > 1` away from `∂Ω` (`hclearance_one`). On `B(a, 1)`, `a ∈ ∂Ω`, the plus
phase `U = Ω \ closure (D₀ ∪ D₁)` therefore agrees with `Ω`: `a ∈ ∂U`, `∂U ∩ B(a, 1) ⊆ ∂Ω`, and the
graph description of `Ω` in a cylinder of radius `≤ 1/4` around `a` is one of `U`. The gap patches
are monotone in their radius (`R₀/8 ⊆ R₀/2`). -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The clipped gap patches are monotone in the clipping radius. -/
theorem section2_tp_gap_mono {n : ℕ} (U : Set (𝔼 n)) (a : 𝔼 n)
    (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ)) (ε R : ℝ) (h : Fin 2 → 𝔼 (n - 1) → ℝ)
    (ξ : 𝔼 (n - 1)) {s t : ℝ} (hst : s ≤ t) :
    section3GapSet U a Q ε R h ξ s ⊆ section3GapSet U a Q ε R h ξ t :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.trans_le hst⟩

/-- Within distance `1` of a point that is `ρ`-far (`ρ > 1`) from `A`, `Ω \ closure A` and `Ω`
agree. -/
theorem section2_tp_mem_iff {n : ℕ} (Ω A : Set (𝔼 n)) (a : 𝔼 n) (ρ : ℝ) (hρ : 1 < ρ)
    (hA : ∀ x ∈ A, ρ ≤ dist x a) (z : 𝔼 n) (hz : dist z a < 1) :
    z ∈ Ω \ closure A ↔ z ∈ Ω := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun hc => ?_⟩⟩
  have := section2_tl_closure_dist hA z hc
  linarith

/-- A frontier point of `Ω` that is `ρ`-far (`ρ > 1`) from `A` is a frontier point of
`Ω \ closure A`. -/
theorem section2_tp_mem_frontier {n : ℕ} (Ω A : Set (𝔼 n)) (hΩ : IsOpen Ω) (a : 𝔼 n) (ρ : ℝ)
    (hρ : 1 < ρ) (hA : ∀ x ∈ A, ρ ≤ dist x a) (ha : a ∈ frontier Ω) :
    a ∈ frontier (Ω \ closure A) := by
  rw [(hΩ.sdiff isClosed_closure).frontier_eq]
  rw [hΩ.frontier_eq] at ha
  refine ⟨Metric.mem_closure_iff.2 fun e he => ?_, fun h => ha.2 h.1⟩
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha.1 (min e 1) (lt_min he one_pos)
  refine ⟨b, (section2_tp_mem_iff Ω A a ρ hρ hA b ?_).2 hb, hab.trans_le (min_le_left _ _)⟩
  rw [dist_comm]
  exact hab.trans_le (min_le_right _ _)

/-- Near such a point the frontier of `Ω \ closure A` lies in the frontier of `Ω`. -/
theorem section2_tp_frontier_subset {n : ℕ} (Ω A : Set (𝔼 n)) (hΩ : IsOpen Ω) (a : 𝔼 n)
    (ρ : ℝ) (hρ : 1 < ρ) (hA : ∀ x ∈ A, ρ ≤ dist x a) :
    frontier (Ω \ closure A) ∩ Metric.ball a 1 ⊆ frontier Ω := by
  rintro z ⟨hz, hza⟩
  rw [(hΩ.sdiff isClosed_closure).frontier_eq] at hz
  rw [hΩ.frontier_eq]
  exact ⟨closure_mono Set.sdiff_subset hz.1,
    fun hzΩ => hz.2 ((section2_tp_mem_iff Ω A a ρ hρ hA z hza).2 hzΩ)⟩

/-- The cylinder of radius `r ≤ 1/4` around `a` lies in `B(a, 1)`. -/
theorem section2_tp_cyl_dist {n : ℕ} (a : 𝔼 n) (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ))
    (y : 𝔼 (n - 1)) (t r : ℝ) (hr : r ≤ 1 / 4) (hy : ‖y‖ < r) (ht : |t| < r) :
    dist (a + Q.symm (WithLp.toLp 2 (y, t))) a < 1 := by
  rw [dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  rw [Real.sqrt_lt' one_pos]
  have h1 : 0 ≤ ‖y‖ := norm_nonneg y
  have h2 : 0 ≤ |t| := abs_nonneg t
  nlinarith

/-- The graph description of `Ω` in a cylinder of radius `r ≤ 1/4` around a `ρ`-far point
(`ρ > 1`) is one of `Ω \ closure A`. -/
theorem section2_tp_graph {n : ℕ} (Ω A : Set (𝔼 n)) (a : 𝔼 n) (ρ : ℝ) (hρ : 1 < ρ)
    (hA : ∀ x ∈ A, ρ ≤ dist x a) (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ))
    (y : 𝔼 (n - 1)) (t r : ℝ) (hr : r ≤ 1 / 4) (hy : ‖y‖ < r) (ht : |t| < r) :
    a + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω \ closure A ↔
      a + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω :=
  section2_tp_mem_iff Ω A a ρ hρ hA _ (section2_tp_cyl_dist a Q y t r hr hy ht)

/-- The printed placement is the inclusion-Hölder placement with identity rotations. -/
theorem section2_tp_placement {n : ℕ} (B D : Fin 2 → TopologicalSpace.Opens (𝔼 n)) (a e : 𝔼 n)
    (ε : ℝ) (hpl : ∀ i, (D i : Set (𝔼 n)) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) • e) '' (B i : Set (𝔼 n))) :
    ∀ i, (D i : Set (𝔼 n)) = (fun x => (LinearIsometryEquiv.refl ℝ (𝔼 n)) x +
      (a + (if i = 0 then ε / 2 else -ε / 2) • e)) '' (B i : Set (𝔼 n)) := by
  intro i
  rw [hpl i]
  congr 1
  funext x
  rw [LinearIsometryEquiv.coe_refl, id_eq]
  abel

end PaperFormalization.Internal

end
