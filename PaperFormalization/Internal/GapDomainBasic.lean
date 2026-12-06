module

public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Openness and boundedness of the full gap

These statements only use continuity and value bounds on the open horizontal
ball. Equality on that ball suffices for equality of the full gap sets.
-/

set_option autoImplicit false

public section
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3_gap_set_isOpen {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) :
    IsOpen (section3GapSet Set.univ a Q ε R h 0 R) := by
  let p := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst
  let t := fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  have ht : Continuous t := (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp
    (continuous_id.sub continuous_const))
  let S := p ⁻¹' Metric.ball 0 R
  have hS : IsOpen S := Metric.isOpen_ball.preimage hp
  have hc (i : Fin 2) : ContinuousOn (fun x => h i (p x)) S :=
    (hh i).comp hp.continuousOn (fun x hx => hx)
  have hb : IsOpen (S ∩ {x | 0 < t x - (-ε / 2 + h 1 (p x))}) :=
    (ht.continuousOn.sub (continuousOn_const.add (hc 1))).isOpen_inter_preimage
      hS isOpen_Ioi
  have hu : IsOpen (S ∩ {x | 0 < ε / 2 + h 0 (p x) - t x}) :=
    ((continuousOn_const.add (hc 0)).sub ht.continuousOn).isOpen_inter_preimage
      hS isOpen_Ioi
  convert hb.inter hu using 1
  ext x
  simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_inter_iff, S, Set.mem_preimage, Metric.mem_ball, dist_zero_right, sub_zero,
    sub_pos, p, t]
  tauto

theorem section3_gap_set_norm_sub_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R M : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i y, y ∈ Metric.ball 0 R → |h i y| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ section3GapSet Set.univ a Q ε R h 0 R) :
    ‖x - a‖ ≤ R + |ε| / 2 + M := by
  have hp : (Q (x - a)).fst ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx.2.1
  have hv₀ := hh 0 _ hp
  have hv₁ := hh 1 _ hp
  have hε₀ := le_abs_self ε
  have hε₁ := neg_abs_le ε
  have hbound : |(Q (x - a)).snd| ≤ |ε| / 2 + M := by
    rw [abs_le]
    have hlo := (abs_le.mp hv₁).1
    have hhi := (abs_le.mp hv₀).2
    constructor <;> linarith only [hx.2.2.1, hx.2.2.2.1, hlo, hhi, hε₀, hε₁]
  have hnorm : ‖Q (x - a)‖ ≤ ‖(Q (x - a)).fst‖ + |(Q (x - a)).snd| := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (Q (x - a))
    rw [Real.norm_eq_abs] at hsq
    nlinarith only [hsq, norm_nonneg (Q (x - a)), norm_nonneg (Q (x - a)).fst,
      abs_nonneg (Q (x - a)).snd,
      mul_nonneg (norm_nonneg (Q (x - a)).fst) (abs_nonneg (Q (x - a)).snd)]
  rw [Q.norm_map] at hnorm
  linarith only [hnorm, hx.2.1, hbound]

theorem section3_gap_set_isBounded {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R M : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i y, y ∈ Metric.ball 0 R → |h i y| ≤ M) :
    Bornology.IsBounded (section3GapSet Set.univ a Q ε R h 0 R) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R + |ε| / 2 + M + ‖a‖, fun x hx => ?_⟩
  calc
    ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ R + |ε| / 2 + M + ‖a‖ :=
      add_le_add (section3_gap_set_norm_sub_le a Q ε R M h hh hx) le_rfl

theorem section3_gap_set_congr_graphs {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, Set.EqOn (h i) (g i) (Metric.ball 0 R)) :
    section3GapSet Set.univ a Q ε R h 0 R = section3GapSet Set.univ a Q ε R g 0 R := by
  ext x
  constructor <;> intro hx
  · have hp : (Q (x - a)).fst ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx.2.1
    exact ⟨hx.1, hx.2.1, by simpa only [← hh 1 hp] using hx.2.2.1,
      by simpa only [← hh 0 hp] using hx.2.2.2.1, hx.2.2.2.2⟩
  · have hp : (Q (x - a)).fst ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx.2.1
    exact ⟨hx.1, hx.2.1, by simpa only [hh 1 hp] using hx.2.2.1,
      by simpa only [hh 0 hp] using hx.2.2.2.1, hx.2.2.2.2⟩
end PaperFormalization.Internal
