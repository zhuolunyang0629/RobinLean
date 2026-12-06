module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Internal.GapDomainMonotone
public import PaperFormalization.Internal.GapDomainWallEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Charts at the wall and the two corner families

The lower chart uses the normalization of (-w, (K+1)R). The maximum of the
squared wall constraint and the lower-graph constraint decreases uniformly
along this axis. Its zero graph represents their intersection as an epigraph.
The upper chart follows by vertical reflection.
-/

set_option autoImplicit false

public section

open scoped NNReal InnerProductSpace
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3_gap_wall_lower_chart {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (hR : 0 < R)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (K : ℝ≥0) (hh₀ : Continuous (h 0)) (hh₁ : LipschitzWith K (h 1))
    (x : EuclideanSpace ℝ (Fin n)) (hxR : ‖(Q (x - a)).fst‖ = R)
    (hxb : -ε / 2 + h 1 (Q (x - a)).fst ≤ (Q (x - a)).snd)
    (hxt : (Q (x - a)).snd < ε / 2 + h 0 (Q (x - a)).fst) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ ∃ C : ℝ≥0, LipschitzOnWith C φ (Metric.ball 0 r) ∧
          ∀ y t, ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  let w := (Q (x - a)).fst
  have hw : ‖w‖ = R := hxR
  let z := (Q (x - a)).snd
  let D : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    WithLp.toLp 2 (-w, ((K : ℝ) + 1) * R)
  have hD : 0 < ‖D‖ := by
    have hh := WithLp.norm_fst_le _ D
    change ‖-w‖ ≤ ‖D‖ at hh
    rw [norm_neg, hw] at hh
    exact lt_of_lt_of_le hR hh
  let α := ‖D‖⁻¹
  let β := α * (((K : ℝ) + 1) * R)
  let v := α • D
  have hα : 0 < α := inv_pos.mpr hD
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    exact inv_mul_cancel₀ hD.ne'
  have hv₁ : v.fst = -α • w := by simp [v, D, smul_neg, neg_smul]
  have hv₂ : v.snd = β := by rfl
  obtain ⟨J, hJ⟩ := gap_axis_frame v hv
  let U : Set (WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :=
    {u | z + u.snd < ε / 2 + h 0 (w + u.fst)}
  have hU : IsOpen U := by
    apply isOpen_lt
    · exact continuous_const.add (WithLp.continuous_snd 2 _ _)
    · exact continuous_const.add (hh₀.comp (continuous_const.add (WithLp.continuous_fst 2 _ _)))
  have h0U : (0 : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, WithLp.zero_fst, WithLp.zero_snd, add_zero] using hxt
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let s := min (R / 4) (δ / 4)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsR : s ≤ R / 4 := min_le_left _ _
  have hsδ : s ≤ δ / 4 := min_le_right _ _
  let A := fun y t => ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ ^ 2 - R ^ 2
  let B := fun y t => h 1 (w + (J (WithLp.toLp 2 (y, t))).fst) - (z + ε / 2) -
    (J (WithLp.toLp 2 (y, t))).snd
  let F := fun y t => max (A y t) (B y t)
  let c := min (α * R ^ 2) (α * R)
  let L := max (3 * R) ((K : ℝ) + 1)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ 3 * R) (le_max_left _ _)
  have hA := gap_wall_constraint_estimates w R α hR hxR hα v hv₁ J hJ s hsR
  have hB := gap_graph_constraint_estimates w R α β (z + ε / 2) hxR hα.le (h 1) K hh₁ v hv₁ hv₂ J hJ
  have hFzero : F 0 0 = 0 := by
    have hB0 : B 0 0 ≤ 0 := by
      change h 1 (w + (J 0).fst) - (z + ε / 2) - (J 0).snd ≤ 0
      rw [map_zero, WithLp.zero_fst, WithLp.zero_snd, add_zero, sub_zero]
      have hb : -ε / 2 + h 1 w ≤ z := hxb
      linarith only [hb]
    have hA0 : A 0 0 = 0 := by
      change ‖w + (J 0).fst‖ ^ 2 - R ^ 2 = 0
      rw [map_zero, WithLp.zero_fst, add_zero, hw, sub_self]
    change max (A 0 0) (B 0 0) = 0
    rw [hA0, max_eq_left hB0]
  have hFcont : ∀ y, Continuous (F y) := by
    intro y
    have hj : Continuous (fun t : ℝ => J (WithLp.toLp 2 (y, t))) :=
      J.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
    have hp := (WithLp.continuous_fst 2 _ _).comp hj
    have hq := (WithLp.continuous_snd 2 _ _).comp hj
    exact (((continuous_const.add hp).norm.pow 2).sub continuous_const).max
      (((hh₁.continuous.comp (continuous_const.add hp)).sub continuous_const).sub hq)
  have hFlip : ∀ y y' t, ‖y‖ < s → ‖y'‖ < s → |t| ≤ s →
      |F y t - F y' t| ≤ L * ‖y - y'‖ := by
    intro y y' t hy hy' ht
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · exact (hA.1 y y' t hy hy' ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hB.1 y y' t).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hFdec : ∀ y u t, ‖y‖ < s → |u| ≤ s → |t| ≤ s → u ≤ t →
      F y t ≤ F y u - c * (t - u) := by
    intro y u t hy hu ht hut
    have ha := hA.2 y u t hy hu ht hut
    have hb := hB.2 y u t hut
    have hrates : β - K * α * R = α * R := by dsimp [β]; ring
    rw [hrates] at hb
    have hca := mul_le_mul_of_nonneg_right (min_le_left (α * R ^ 2) (α * R)) (sub_nonneg.mpr hut)
    have hcb := mul_le_mul_of_nonneg_right (min_le_right (α * R ^ 2) (α * R)) (sub_nonneg.mpr hut)
    apply max_le
    · have hm : A y u ≤ F y u := le_max_left _ _
      linarith only [ha, hca, hm]
    · have hm : B y u ≤ F y u := le_max_right _ _
      linarith only [hb, hcb, hm]
  obtain ⟨r, hr, hrs, φ, hφ0, hφL, hφ⟩ :=
    gap_decreasing_zero_chart F s c L hs hc hL hFzero hFcont hFlip hFdec
  let Q' := Q.trans J.symm
  refine ⟨r, hr, Q', φ, hφ0, _, hφL, ?_⟩
  intro y t hy ht
  have hnorm := gap_frame_norm_bound J y t
  have hmem : J (WithLp.toLp 2 (y, t)) ∈ U := by
    apply hδU
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hnorm, hy, ht, hrs, hsδ, hδ]
  have hut : z + (J (WithLp.toLp 2 (y, t))).snd <
      ε / 2 + h 0 (w + (J (WithLp.toLp 2 (y, t))).fst) := hmem
  have hcoord : Q (x + Q'.symm (WithLp.toLp 2 (y, t)) - a) =
      Q (x - a) + J (WithLp.toLp 2 (y, t)) := by
    change Q (x + Q.symm (J (WithLp.toLp 2 (y, t))) - a) = _
    rw [show x + Q.symm (J (WithLp.toLp 2 (y, t))) - a =
      (x - a) + Q.symm (J (WithLp.toLp 2 (y, t))) by abel, map_add, Q.apply_symm_apply]
  rw [← hφ y t hy ht]
  simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, hcoord,
    WithLp.add_fst, WithLp.add_snd, sub_zero]
  change (‖w + (J (WithLp.toLp 2 (y, t))).fst‖ < R ∧
    -ε / 2 + h 1 (w + (J (WithLp.toLp 2 (y, t))).fst) < z + (J (WithLp.toLp 2 (y, t))).snd ∧
    z + (J (WithLp.toLp 2 (y, t))).snd < ε / 2 + h 0 (w + (J (WithLp.toLp 2 (y, t))).fst) ∧
    ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ < R) ↔ max (A y t) (B y t) < 0
  rw [max_lt_iff]
  have ha : (A y t < 0) ↔ ‖w + (J (WithLp.toLp 2 (y, t))).fst‖ < R := by
    dsimp [A]
    constructor <;> intro hh <;> nlinarith only [hh, hR, norm_nonneg (w + (J (WithLp.toLp 2 (y, t))).fst)]
  have hb : (B y t < 0) ↔ -ε / 2 + h 1 (w + (J (WithLp.toLp 2 (y, t))).fst) <
      z + (J (WithLp.toLp 2 (y, t))).snd := by dsimp [B]; constructor <;> intro hh <;> linarith only [hh]
  rw [ha, hb]
  tauto

theorem section3_gap_wall_upper_chart {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (hR : 0 < R) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (K : ℝ≥0) (hh₀ : LipschitzWith K (h 0)) (hh₁ : Continuous (h 1))
    (x : EuclideanSpace ℝ (Fin n)) (hxR : ‖(Q (x - a)).fst‖ = R)
    (hxb : -ε / 2 + h 1 (Q (x - a)).fst < (Q (x - a)).snd)
    (hxt : (Q (x - a)).snd ≤ ε / 2 + h 0 (Q (x - a)).fst) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ ∃ C : ℝ≥0, LipschitzOnWith C φ (Metric.ball 0 r) ∧
          ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
            ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  let J := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - 1))))
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
  let Q' := Q.trans J
  let g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := ![fun y => -h 1 y, fun y => -h 0 y]
  have hp (u : EuclideanSpace ℝ (Fin n)) : (Q' (u - a)).fst = (Q (u - a)).fst := rfl
  have hv (u : EuclideanSpace ℝ (Fin n)) : (Q' (u - a)).snd = -(Q (u - a)).snd := rfl
  have heq : section3GapSet Set.univ a Q' ε R g 0 R =
      section3GapSet Set.univ a Q ε R h 0 R := by
    ext u
    simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, hp, hv, sub_zero]
    change (‖(Q (u - a)).fst‖ < R ∧
      -ε / 2 + -h 0 (Q (u - a)).fst < -(Q (u - a)).snd ∧
      -(Q (u - a)).snd < ε / 2 + -h 1 (Q (u - a)).fst ∧
      ‖(Q (u - a)).fst‖ < R) ↔ _
    constructor <;> rintro ⟨hr, hb, ht, hr'⟩
    · exact ⟨hr, by linarith only [ht], by linarith only [hb], hr'⟩
    · exact ⟨hr, by linarith only [ht], by linarith only [hb], hr'⟩
  have hg₀ : Continuous (g 0) := hh₁.neg
  have hg₁ : LipschitzWith K (g 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [g, Matrix.cons_val_one, Matrix.cons_val_zero, dist_neg_neg] using hh₀.dist_le_mul y z
  have hxb' : -ε / 2 + g 1 (Q' (x - a)).fst ≤ (Q' (x - a)).snd := by
    rw [hv, hp]
    change -ε / 2 + -h 0 (Q (x - a)).fst ≤ -(Q (x - a)).snd
    linarith only [hxt]
  have hxt' : (Q' (x - a)).snd < ε / 2 + g 0 (Q' (x - a)).fst := by
    rw [hv, hp]
    change -(Q (x - a)).snd < ε / 2 + -h 1 (Q (x - a)).fst
    linarith only [hxb]
  obtain ⟨r, hr, Q'', φ, hφ, C, hφL, hc⟩ :=
    section3_gap_wall_lower_chart a Q' ε R hR g K hg₀ hg₁ x (by rw [hp]; exact hxR) hxb' hxt'
  exact ⟨r, hr, Q'', φ, hφ, C, hφL, by simpa only [heq] using hc⟩

end PaperFormalization.Internal
