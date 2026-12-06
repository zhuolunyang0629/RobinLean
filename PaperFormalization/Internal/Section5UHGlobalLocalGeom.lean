module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Gap chart geometry for the global-to-local passage

Open regions above and below a face graph, and the closure of the full gap over the open
chart ball: a closure point is a gap point or a face point.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal

namespace PaperFormalization.Internal

section Side

variable {n : ℕ}

/-- Points strictly above a continuous graph over the open chart ball form an open set. -/
theorem section5UH_isOpen_above (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R c : ℝ) {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContinuousOn f (ball 0 R)) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R ∧
      c + f (Q (x - a)).fst < (Q (x - a)).snd} := by
  let p := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst
  let t := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  have ht : Continuous t := (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  let S := p ⁻¹' ball 0 R
  have hS : IsOpen S := isOpen_ball.preimage hp
  have hc : ContinuousOn (fun x => f (p x)) S := hf.comp hp.continuousOn (fun x hx => hx)
  have hb : IsOpen (S ∩ {x | 0 < t x - (c + f (p x))}) :=
    (ht.continuousOn.sub (continuousOn_const.add hc)).isOpen_inter_preimage hS isOpen_Ioi
  convert hb using 1
  ext x
  simp only [Set.mem_inter_iff, S, Set.mem_preimage, mem_ball, dist_zero_right, sub_pos, p, t,
    Set.mem_ofPred_eq]

/-- Points strictly below a continuous graph over the open chart ball form an open set. -/
theorem section5UH_isOpen_below (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R c : ℝ) {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContinuousOn f (ball 0 R)) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R ∧
      (Q (x - a)).snd < c + f (Q (x - a)).fst} := by
  let p := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst
  let t := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  have ht : Continuous t := (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  let S := p ⁻¹' ball 0 R
  have hS : IsOpen S := isOpen_ball.preimage hp
  have hc : ContinuousOn (fun x => f (p x)) S := hf.comp hp.continuousOn (fun x hx => hx)
  have hb : IsOpen (S ∩ {x | 0 < (c + f (p x)) - t x}) :=
    ((continuousOn_const.add hc).sub ht.continuousOn).isOpen_inter_preimage hS isOpen_Ioi
  convert hb using 1
  ext x
  simp only [Set.mem_inter_iff, S, Set.mem_preimage, mem_ball, dist_zero_right, sub_pos, p, t,
    Set.mem_ofPred_eq]

/-- On the closure of the full gap, over the open chart ball, the vertical coordinate lies
between the two face heights. -/
theorem section5UH_closure_gap_bounds (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (section3GapSet univ a Q ε R h 0 R)) (hxR : ‖(Q (x - a)).fst‖ < R) :
    -ε / 2 + h 1 (Q (x - a)).fst ≤ (Q (x - a)).snd ∧
      (Q (x - a)).snd ≤ ε / 2 + h 0 (Q (x - a)).fst := by
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hyO, hyW⟩ := mem_closure_iff.1 hx _
      (section5UH_isOpen_below a Q R (-ε / 2) (hh 1)) ⟨hxR, hlt⟩
    simp only [section3GapSet, Set.mem_ofPred_eq] at hyW hyO
    linarith [hyW.2.2.1, hyO.2]
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hyO, hyW⟩ := mem_closure_iff.1 hx _
      (section5UH_isOpen_above a Q R (ε / 2) (hh 0)) ⟨hxR, hlt⟩
    simp only [section3GapSet, Set.mem_ofPred_eq] at hyW hyO
    linarith [hyW.2.2.2.1, hyO.2]

/-- A closure point of the full gap over the open chart ball is a gap point or a face point. -/
theorem section5UH_closure_gap_cases (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (section3GapSet univ a Q ε R h 0 R)) (hxR : ‖(Q (x - a)).fst‖ < R) :
    x ∈ section3GapSet univ a Q ε R h 0 R ∨ x ∈ section3Graph a Q ε R h 0 ∨
      x ∈ section3Graph a Q ε R h 1 := by
  obtain ⟨h1, h2⟩ := section5UH_closure_gap_bounds a Q ε R h hh hx hxR
  rcases h2.lt_or_eq with h2 | h2
  · rcases h1.lt_or_eq with h1 | h1
    · left
      simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero]
      exact ⟨hxR, h1, h2, hxR⟩
    · right; right
      refine ⟨hxR, ?_⟩
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
      linarith
  · right; left
    refine ⟨hxR, ?_⟩
    simp only [ite_true]
    linarith

/-- A closure point of the gap that lies in an open set missing both faces is a gap point. -/
theorem section5UH_closure_gap_mem (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R)) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hgraph : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, x ∉ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (section3GapSet univ a Q ε R h 0 R)) (hxU : x ∈ U)
    (hxR : ‖(Q (x - a)).fst‖ < R) : x ∈ section3GapSet univ a Q ε R h 0 R := by
  rcases section5UH_closure_gap_cases a Q ε R h hh hx hxR with hW | hg | hg
  · exact hW
  · exact absurd hxU (hgraph 0 x hg)
  · exact absurd hxU (hgraph 1 x hg)

theorem section5UH_norm_le_fst_add_snd {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (v : WithLp 2 (α × β)) : ‖v‖ ≤ ‖v.fst‖ + ‖v.snd‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 v
  have h1 := norm_nonneg v.fst
  have h2 := norm_nonneg v.snd
  nlinarith [norm_nonneg v]

end Side

end PaperFormalization.Internal

end
