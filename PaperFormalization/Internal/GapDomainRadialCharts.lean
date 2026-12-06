module

public import PaperFormalization.Internal.GapDomainWallCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inward radial charts at strict wall points

Both graph inequalities remain strict in a small cylinder. The wall alone
therefore supplies the graph, with a purely inward radial vertical axis.
-/

set_option autoImplicit false

public section

open scoped NNReal
open PaperFormalization.Section3
namespace PaperFormalization.Internal

/-- At a strict wall point both graph inequalities are inactive; the chart axis is radial. -/
theorem section3_gap_wall_radial_chart {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (hR : 0 < R)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, Continuous (h i))
    (x : EuclideanSpace ℝ (Fin n)) (hxR : ‖(Q (x - a)).fst‖ = R)
    (hxb : -ε / 2 + h 1 (Q (x - a)).fst < (Q (x - a)).snd)
    (hxt : (Q (x - a)).snd < ε / 2 + h 0 (Q (x - a)).fst) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      (∀ t : ℝ, Q (Q'.symm (WithLp.toLp 2 (0, t))) =
        t • WithLp.toLp 2 (-R⁻¹ • (Q (x - a)).fst, 0)) ∧
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ ∃ C : ℝ≥0, LipschitzOnWith C φ (Metric.ball 0 r) ∧
          ∀ y t, ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  let w := (Q (x - a)).fst
  have hw : ‖w‖ = R := hxR
  let z := (Q (x - a)).snd
  let v : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    WithLp.toLp 2 (-R⁻¹ • w, 0)
  have hv : ‖v‖ = 1 := by
    simp only [v, WithLp.norm_toLp_fst, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_inv, abs_of_pos hR, hw]
    exact inv_mul_cancel₀ hR.ne'
  obtain ⟨J, hJ⟩ := gap_axis_frame v hv
  let s := R / 4
  have hs : 0 < s := by positivity
  let A := fun y t => ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ ^ 2 - R ^ 2
  have hA := gap_wall_constraint_estimates w R R⁻¹ hR hxR (inv_pos.mpr hR)
    v rfl J hJ s le_rfl
  have hA0 : A 0 0 = 0 := by
    change ‖w + (J 0).fst‖ ^ 2 - R ^ 2 = 0
    rw [map_zero, WithLp.zero_fst, add_zero, hw, sub_self]
  have hAc : ∀ y, Continuous (A y) := by
    intro y
    have hj : Continuous (fun t : ℝ => J (WithLp.toLp 2 (y, t))) :=
      J.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
    exact (((continuous_const.add ((WithLp.continuous_fst 2 _ _).comp hj)).norm.pow 2).sub continuous_const)
  obtain ⟨r₀, hr₀, hr₀s, φ, hφ0, hφL, hφ⟩ := gap_decreasing_zero_chart A s
    (R⁻¹ * R ^ 2) (3 * R) hs (by positivity) (by positivity) hA0 hAc hA.1 hA.2
  let p := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).fst
  let q := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  have hq : Continuous q := (WithLp.continuous_snd 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  let U := {u | -ε / 2 + h 1 (p u) < q u ∧ q u < ε / 2 + h 0 (p u)}
  have hU : IsOpen U := (isOpen_lt (continuous_const.add ((hh 1).comp hp)) hq).inter
    (isOpen_lt hq (continuous_const.add ((hh 0).comp hp)))
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x ⟨hxb, hxt⟩
  let r := min r₀ (δ / 3)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrδ : r ≤ δ / 3 := min_le_right _ _
  let Q' := Q.trans J.symm
  refine ⟨r, hr, Q', ?_, φ, hφ0, _, hφL.mono (Metric.ball_subset_ball hrr₀), ?_⟩
  · intro t
    change Q (Q.symm (J (WithLp.toLp 2 (0, t)))) = t • v
    rw [Q.apply_symm_apply, hJ]
  · intro y t hy ht
    let u := x + Q'.symm (WithLp.toLp 2 (y, t))
    have hcoord : Q (u - a) = Q (x - a) + J (WithLp.toLp 2 (y, t)) := by
      change Q (x + Q.symm (J (WithLp.toLp 2 (y, t))) - a) = _
      rw [show x + Q.symm (J (WithLp.toLp 2 (y, t))) - a =
        (x - a) + Q.symm (J (WithLp.toLp 2 (y, t))) by abel, map_add, Q.apply_symm_apply]
    have hu : u ∈ U := by
      apply hδU
      rw [Metric.mem_ball, dist_eq_norm]
      have he : u - x = Q.symm (J (WithLp.toLp 2 (y, t))) := by dsimp [u, Q']; abel
      rw [he, Q.symm.norm_map]
      have hn := gap_frame_norm_bound J y t
      linarith only [hn, hy, ht, hrδ, hδ]
    rw [← hφ y t (lt_of_lt_of_le hy hrr₀) (lt_of_lt_of_le ht hrr₀)]
    change u ∈ section3GapSet Set.univ a Q ε R h 0 R ↔ A y t < 0
    have hrad : (A y t < 0) ↔ ‖(Q (u - a)).fst‖ < R := by
      simp only [hcoord, WithLp.add_fst]
      change ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ ^ 2 - R ^ 2 < 0 ↔
        ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ < R
      constructor <;> intro hlt <;> nlinarith only [hlt, hR,
        norm_nonneg (w + (J (WithLp.toLp 2 (y, t))).fst)]
    rw [hrad]
    simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero]
    change (‖(Q (u - a)).fst‖ < R ∧ -ε / 2 + h 1 (p u) < q u ∧
      q u < ε / 2 + h 0 (p u) ∧ ‖(Q (u - a)).fst‖ < R) ↔ ‖(Q (u - a)).fst‖ < R
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, hu.1, hu.2, hh⟩⟩

end PaperFormalization.Internal
