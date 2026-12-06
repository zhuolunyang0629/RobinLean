module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Closure
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # THICK: geometry of the two regimes

Near regime: a gap point `x ∉ closure D` that is `r`-close to a point of `D` is `r`-close to a
frontier point of `D`; at a frontier point `x₀` of `Dᵢ` the ball `B(x₀, 4t)` (`4t ≤ 1 < ρ`,
`4t < ε`) lies in `Ω` and misses `closure D_l`, `l ≠ i`. Far regime: if every point of
`closure (D₀ ∪ D₁)` (in particular the two face points over `x`) is `r`-far from a gap point `x`
over `‖t‖ < R/2`, the ball `B(x, ρ₁)` (`ρ₁ ≤ R/2`, `(1 + Lᵢ) ρ₁ ≤ r`) lies in the full gap
`section3GapSet univ … R`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- A point outside `closure D` that is `r`-close to a point of `D` is `r`-close to `frontier D`. -/
theorem section5_thick_frontier_near {n : ℕ} (D : Set (𝔼 n)) (x p : 𝔼 n) (r : ℝ)
    (hx : x ∉ closure D) (hp : p ∈ D) (hxp : dist x p < r) :
    ∃ x₀ ∈ frontier D, dist x x₀ < r := by
  by_contra hcon
  have hcon' : ∀ y ∈ frontier ((closure D)ᶜ), r ≤ dist x y := by
    intro y hy
    rw [frontier_compl] at hy
    exact not_lt.1 fun h => hcon ⟨y, frontier_closure_subset hy, h⟩
  have hr : 0 < r := dist_nonneg.trans_lt hxp
  have hsub := section2_tl_ball_subset (closure D)ᶜ isClosed_closure.isOpen_compl x hx r hr hcon'
  exact hsub (by rw [Metric.mem_ball, dist_comm]; exact hxp) (subset_closure hp)

/-- Each of the two sets lies in their union. -/
theorem section5_thick_subset_union {α : Type*} (S : Fin 2 → Set α) (i : Fin 2) :
    S i ⊆ S 0 ∪ S 1 := by
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hfin i with rfl | rfl
  · exact Set.subset_union_left
  · exact Set.subset_union_right

/-- The gap between the two inclusions passes to their closures. -/
theorem section5_thick_closure_gap {n : ℕ} (D : Fin 2 → Set (𝔼 n)) (ε : ℝ)
    (hgap : ∀ x ∈ D 0, ∀ y ∈ D 1, ε ≤ dist x y) :
    ∀ x ∈ closure (D 0), ∀ y ∈ closure (D 1), ε ≤ dist x y := by
  have h1 : ∀ y ∈ D 1, ∀ x ∈ closure (D 0), ε ≤ dist x y := fun y hy =>
    section2_tl_closure_dist fun x hx => hgap x hx y hy
  intro x hx
  have h2 : ∀ y ∈ D 1, ε ≤ dist y x := fun y hy => by rw [dist_comm]; exact h1 y hy x hx
  intro y hy
  rw [dist_comm]
  exact section2_tl_closure_dist h2 y hy

/-- Near regime: the ball of the separated estimate at a frontier point lies in `Ω` and misses the other inclusion. -/
theorem section5_thick_near_geom {n : ℕ} (Ω : Set (𝔼 n)) (hΩ : IsOpen Ω) (D : Fin 2 → Set (𝔼 n))
    (hDin : ∀ i, D i ⊆ Ω) (ρ : ℝ) (hρ : 1 < ρ)
    (hcl : ∀ x ∈ D 0 ∪ D 1, ∀ y ∈ frontier Ω, ρ ≤ dist x y)
    (ε : ℝ) (hgap : ∀ x ∈ D 0, ∀ y ∈ D 1, ε ≤ dist x y)
    (t : ℝ) (ht : 0 < t) (ht1 : 4 * t ≤ 1) (htε : 4 * t < ε)
    (i : Fin 2) (x₀ : 𝔼 n) (hx₀ : x₀ ∈ frontier (D i)) :
    Metric.ball x₀ (4 * t) ⊆ Ω ∧
      ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ (4 * t)) (closure (D l)) := by
  have hx₀c : x₀ ∈ closure (D i) := frontier_subset_closure hx₀
  have hx₀u : x₀ ∈ closure (D 0 ∪ D 1) := by
    refine closure_mono ?_ hx₀c
    exact section5_thick_subset_union D i
  have hm := section2_tl_mem_of_closure Ω hΩ (D 0 ∪ D 1) (Set.union_subset (hDin 0) (hDin 1)) ρ
    (by linarith) hcl x₀ hx₀u
  refine ⟨section2_tl_ball_subset Ω hΩ x₀ hm.1 (4 * t) (by linarith)
    fun y hy => by linarith [hm.2 y hy], fun l hl => Set.disjoint_left.2 fun y hyB hyD => ?_⟩
  have hcg := section5_thick_closure_gap D ε hgap
  rw [Metric.mem_ball] at hyB
  have hfin : ∀ i l : Fin 2, l ≠ i → (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) := by decide
  have hil := hfin i l hl
  rcases hil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := hcg x₀ hx₀c y hyD
    rw [dist_comm] at this
    linarith
  · have := hcg y hyD x₀ hx₀c
    linarith

/-- The distance from a point to the point of the same chart column at height `z`. -/
theorem section5_thick_column_dist {n : ℕ} (a : 𝔼 n) (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ))
    (x : 𝔼 n) (z : ℝ) :
    dist x (a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, z))) = |(Q (x - a)).snd - z| := by
  have he : x - (a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, z))) =
      (x - a) - Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, z)) := by abel
  have h1 : (WithLp.toLp 2 ((Q (x - a)).fst, z)).fst = (Q (x - a)).fst := rfl
  have h2 : (WithLp.toLp 2 ((Q (x - a)).fst, z)).snd = z := rfl
  rw [dist_eq_norm, he, ← Q.norm_map, map_sub, Q.apply_symm_apply, WithLp.prod_norm_eq_of_L2,
    WithLp.sub_fst, WithLp.sub_snd, h1, h2, sub_self, norm_zero,
    show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The face point over the chart column of `x` lies on the graph. -/
theorem section5_thick_face_mem {n : ℕ} (a : 𝔼 n) (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ))
    (ε R : ℝ) (h : Fin 2 → 𝔼 (n - 1) → ℝ) (i : Fin 2) (t : 𝔼 (n - 1)) (ht : ‖t‖ < R) :
    a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) ∈
      section3Graph a Q ε R h i := by
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, Q.apply_symm_apply, WithLp.toLp_fst]
    exact ht
  · rw [add_sub_cancel_left, Q.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Far regime: the ball `B(x, ρ₁)` lies in the full gap. -/
theorem section5_thick_far_geom {n : ℕ} (a : 𝔼 n) (Q : 𝔼 n ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (n - 1) × ℝ))
    (ε R : ℝ) (h : Fin 2 → 𝔼 (n - 1) → ℝ) (L : Fin 2 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hlip : ∀ i, ∀ s ∈ Metric.ball (0 : 𝔼 (n - 1)) R, ∀ t ∈ Metric.ball (0 : 𝔼 (n - 1)) R,
      ‖h i s - h i t‖ ≤ L i * ‖s - t‖)
    (A : Set (𝔼 n)) (hfaces : ∀ i, section3Graph a Q ε R h i ⊆ A)
    (U : Set (𝔼 n)) (r ρ₁ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₁R : ρ₁ ≤ R / 2)
    (hρ₁0 : (1 + L 0) * ρ₁ ≤ r) (hρ₁1 : (1 + L 1) * ρ₁ ≤ r)
    (x : 𝔼 n) (hx : x ∈ section3GapSet U a Q ε R h 0 (R / 2))
    (hfar : ∀ p ∈ A, r ≤ dist p x) :
    Metric.ball x ρ₁ ⊆ section3GapSet Set.univ a Q ε R h 0 R := by
  obtain ⟨-, hxR, hxlo, hxup, hxR2⟩ := hx
  rw [sub_zero] at hxR2
  have hxB : (Q (x - a)).fst ∈ Metric.ball (0 : 𝔼 (n - 1)) R := by
    rw [mem_ball_zero_iff]
    exact hxR
  have hR : 0 < R := by linarith
  have hP0 := hfar _ (hfaces 0 (section5_thick_face_mem a Q ε R h 0 _ hxR))
  have hP1 := hfar _ (hfaces 1 (section5_thick_face_mem a Q ε R h 1 _ hxR))
  rw [dist_comm, section5_thick_column_dist] at hP0 hP1
  rw [ite_eq_left rfl] at hP0
  rw [ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide)] at hP1
  rw [abs_of_neg (by linarith)] at hP0
  rw [abs_of_pos (by linarith)] at hP1
  intro y hy
  rw [Metric.mem_ball] at hy
  have hYX : Q (y - a) - Q (x - a) = Q (y - x) := by
    rw [← map_sub]
    congr 1
    abel
  have hnorm : ‖Q (y - a) - Q (x - a)‖ < ρ₁ := by
    rw [hYX, Q.norm_map, ← dist_eq_norm]
    exact hy
  have hfst : ‖(Q (y - a)).fst - (Q (x - a)).fst‖ < ρ₁ := by
    rw [← WithLp.sub_fst]
    exact (WithLp.norm_fst_le _ _).trans_lt hnorm
  have hsnd : |(Q (y - a)).snd - (Q (x - a)).snd| < ρ₁ := by
    rw [← WithLp.sub_snd, ← Real.norm_eq_abs]
    exact (WithLp.norm_snd_le _ _).trans_lt hnorm
  have hyR : ‖(Q (y - a)).fst‖ < R := by
    have := norm_sub_norm_le (Q (y - a)).fst (Q (x - a)).fst
    linarith
  have hyB : (Q (y - a)).fst ∈ Metric.ball (0 : 𝔼 (n - 1)) R := by
    rw [mem_ball_zero_iff]
    exact hyR
  have hh : ∀ i, |h i (Q (y - a)).fst - h i (Q (x - a)).fst| ≤ L i * ρ₁ := fun i => by
    rw [← Real.norm_eq_abs]
    exact (hlip i _ hyB _ hxB).trans (mul_le_mul_of_nonneg_left hfst.le (hL i))
  have h0 := abs_le.1 (hh 0)
  have h1 := abs_le.1 (hh 1)
  have hs := abs_lt.1 hsnd
  refine ⟨Set.mem_univ _, hyR, ?_, ?_, by rw [sub_zero]; exact hyR⟩
  · linarith
  · linarith

end PaperFormalization.Internal

end
