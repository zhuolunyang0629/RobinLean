module

public import PaperFormalization.Internal.Section5UHStatementsB10B11
public import PaperFormalization.Internal.Section5UHGapPathIncrement
public import PaperFormalization.Internal.Section5UHPatchVolume
public import PaperFormalization.Internal.Section5UHPatchAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 5 (Lemma 5.5): pointwise amplitude at a patch centre

`section5_patch_amplitude` proves `section5_patch_amplitude_statement`. The oscillation of `v` over
the patch `N` is at most `K r L` (flattened straight paths from the centre,
`section5_uh_gap_path_increment`); if `|v x₀ - c| > K r L` then `|v - c| ≥ |v x₀ - c| - K r L` on
`N`, and the volume comparison `vol N₂ ≤ V vol N` (`section5_uh_patch_volume_le`) with the averaged
L² bound gives `|v x₀ - c| - K r L ≤ V m` (`section5_uh_avg_lower`). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Points of a gap patch lie in a fixed closed ball around `a`. -/
theorem section5_uh_gapSet_subset_closedBall {n : ℕ} {R c₁ c₂ ε : ℝ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    section3GapSet Set.univ a Q ε R h ξ s ⊆ Metric.closedBall a (R + ε + c₂ * R ^ 2) := by
  intro x hx
  obtain ⟨-, hxR, hx1, hx2, -⟩ := hx
  have htR : (Q (x - a)).fst ∈ Metric.ball 0 R := mem_ball_zero_iff.mpr hxR
  obtain ⟨-, hq0'⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 0) htR)
  obtain ⟨hq1, -⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 1) htR)
  have hT : c₂ * ‖(Q (x - a)).fst‖ ^ 2 ≤ c₂ * R ^ 2 := by
    have h0 := norm_nonneg (Q (x - a)).fst
    have : ‖(Q (x - a)).fst‖ ^ 2 ≤ R ^ 2 := by gcongr
    exact mul_le_mul_of_nonneg_left this hc₂.le
  have hs : |(Q (x - a)).snd| ≤ ε + c₂ * R ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hn : ‖x - a‖ ≤ ‖(Q (x - a)).fst‖ + |(Q (x - a)).snd| := by
    rw [← Q.norm_map]
    exact section5_uh_toLp_norm_le (Q (x - a)).fst (Q (x - a)).snd
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith

theorem section5_patch_amplitude : section5_patch_amplitude_statement := by
  intro n R c₁ c₂ hR hc₁ hc₂
  have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (1 + 6 * c₂) / min 1 c₁ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; positivity
  have hΛm : Λ * min 1 c₁ = 1 + 6 * c₂ := by rw [hΛdef]; exact div_mul_cancel₀ _ hm.ne'
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = 2 ^ (n - 1) * (4 * (1 + 6 * c₂) / min 1 c₁) := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 4 * (1 + 6 * c₂) / min 1 c₁ := by
      rw [le_div_iff₀ hm]
      have := min_le_left 1 c₁
      linarith
    rw [hVdef]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by positivity)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (1 + 3 * c₂) + Λ * (4 * (1 + 6 * c₂) * R + 4 * c₂) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨V + K, by positivity, ?_⟩
  intro ε c L m a Q h v x₀ hε hεR hL hm0 hg hx₀
  dsimp only
  intro hvd hDv havg
  set ξ := (Q (x₀ - a)).fst with hξdef
  set r := section3Scale ε ξ with hrdef
  obtain ⟨-, hx₀R, hx₀1, hx₀2, hx₀B⟩ := hx₀
  have hξR : ‖ξ‖ < R := hx₀R
  have hξ2 : ‖ξ‖ < R / 2 := by rw [sub_zero] at hx₀B; exact hx₀B
  have hX := norm_nonneg ξ
  have hq0 : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hrq : r = Real.sqrt (ε + ‖ξ‖ ^ 2) / 4 := rfl
  have hr0 : 0 < r := by rw [hrq]; positivity
  have hr2 : 16 * r ^ 2 = ε + ‖ξ‖ ^ 2 := by
    rw [hrq, div_pow, Real.sq_sqrt hq0.le]; ring
  have hξsq : ‖ξ‖ ^ 2 < (R / 2) ^ 2 := by gcongr
  have hrR : r < R / 4 := by
    have h1 : r ^ 2 < (R / 4) ^ 2 := by linarith [sq_nonneg R]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hcont : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hNopen := section5_uh_gap_set_isOpen a Q ε R h hcont ξ r
  have hx₀N : x₀ ∈ section3GapSet Set.univ a Q ε R h ξ r := by
    refine ⟨trivial, hx₀R, hx₀1, hx₀2, ?_⟩
    show ‖ξ - ξ‖ < r
    rw [sub_self, norm_zero]; exact hr0
  have hballR : Metric.ball ξ r ⊆ Metric.ball 0 R := by
    intro t ht
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have := norm_le_norm_add_norm_sub' t ξ
    linarith
  have hξball : ξ ∈ Metric.ball ξ r := Metric.mem_ball_self hr0
  have hδξ := section5_uh_gap_height_ge hg hε.le (hballR hξball)
  have hδξ' := section5_uh_gap_height_le hg hc₂ hε.le (hballR hξball)
    (show ‖ξ - ξ‖ ≤ 0 by rw [sub_self, norm_zero]) (by linarith)
  -- oscillation over the patch
  have hosc : ∀ x ∈ section3GapSet Set.univ a Q ε R h ξ r, |v x - v x₀| ≤ L * (K * r) := by
    intro x hx
    obtain ⟨-, hxR, hx1, hx2, hxB⟩ := hx
    have htball : (Q (x - a)).fst ∈ Metric.ball ξ r := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hxB
    have hsegB : segment ℝ ξ (Q (x - a)).fst ⊆ Metric.ball ξ r :=
      (convex_ball ξ r).segment_subset hξball htball
    have hΛgoal : ∀ t ∈ segment ℝ ξ (Q (x - a)).fst,
        ε + h 0 t - h 1 t ≤ Λ * (ε + h 0 ξ - h 1 ξ) := by
      intro t ht
      have htB := hsegB ht
      have htξ : ‖t - ξ‖ ≤ r := by
        rw [Metric.mem_ball, dist_eq_norm] at htB; exact htB.le
      have hup := section5_uh_gap_height_le hg hc₂ hε.le (hballR htB) htξ (by linarith)
      calc ε + h 0 t - h 1 t ≤ (1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2) := hup
        _ = Λ * (min 1 c₁ * (ε + ‖ξ‖ ^ 2)) := by rw [← mul_assoc, hΛm]
        _ ≤ Λ * (ε + h 0 ξ - h 1 ξ) := mul_le_mul_of_nonneg_left hδξ hΛ0
    have hvgoal : ∀ z : EuclideanSpace ℝ (Fin n),
        (Q (z - a)).fst ∈ segment ℝ ξ (Q (x - a)).fst →
        -ε / 2 + h 1 (Q (z - a)).fst < (Q (z - a)).snd →
        (Q (z - a)).snd < ε / 2 + h 0 (Q (z - a)).fst →
        DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖ ≤ L := by
      intro z hz hz1 hz2
      have hzB := hsegB hz
      have hzN : z ∈ section3GapSet Set.univ a Q ε R h ξ r := by
        refine ⟨trivial, mem_ball_zero_iff.mp (hballR hzB), hz1, hz2, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hzB
        exact hzB
      exact ⟨(hvd z hzN).differentiableAt (hNopen.mem_nhds hzN), hDv z hzN⟩
    have hinc := section5_uh_gap_path_increment (Λ := Λ) (L := L) hc₂ hε hL hg hc₁.le
      (hsegB.trans hballR) hx₀1 hx₀2 hx1 hx2 hΛgoal hvgoal
    have hΔt : ‖(Q (x - a)).fst - ξ‖ ≤ r := hxB.le
    have hl0 := section5_uh_graph_lipschitz hg hc₂ 0 (hballR htball) (hballR hξball)
    have hl1 := section5_uh_graph_lipschitz hg hc₂ 1 (hballR htball) (hballR hξball)
    obtain ⟨-, hl0'⟩ := abs_le.mp hl0
    obtain ⟨hl1', -⟩ := abs_le.mp hl1
    have g0 := mul_le_mul_of_nonneg_left hΔt hc₂.le
    have hΔs : |(Q (x - a)).snd - (Q (x₀ - a)).snd| ≤
        (1 + 6 * c₂) * (ε + ‖ξ‖ ^ 2) + c₂ * r := by
      obtain ⟨hl0'', -⟩ := abs_le.mp hl0
      obtain ⟨-, hl1''⟩ := abs_le.mp hl1
      have hx₀1' : -ε / 2 + h 1 ξ < (Q (x₀ - a)).snd := hx₀1
      have hx₀2' : (Q (x₀ - a)).snd < ε / 2 + h 0 ξ := hx₀2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have f1 : r * r ≤ R / 4 * r := mul_le_mul_of_nonneg_right hrR.le hr0.le
    have f2 := mul_le_mul_of_nonneg_left f1 hc₂.le
    have f3 : c₂ * (16 * r ^ 2) = c₂ * (ε + ‖ξ‖ ^ 2) := by rw [hr2]
    have hinner : |(Q (x - a)).snd - (Q (x₀ - a)).snd| + 3 * c₂ * ‖(Q (x - a)).fst - ξ‖ ≤
        4 * (1 + 6 * c₂) * R * r + 4 * c₂ * r := by
      linarith
    have g1 := mul_le_mul_of_nonneg_left hinner hΛ0
    have g2 := mul_le_mul_of_nonneg_left hΔt (by positivity : (0 : ℝ) ≤ 1 + 3 * c₂)
    have hsum : (1 + 3 * c₂) * ‖(Q (x - a)).fst - ξ‖ +
        Λ * (|(Q (x - a)).snd - (Q (x₀ - a)).snd| + 3 * c₂ * ‖(Q (x - a)).fst - ξ‖) ≤ K * r := by
      rw [hKdef]
      linarith
    exact hinc.trans (mul_le_mul_of_nonneg_left hsum hL)
  -- conclusion
  have hKr : L * (K * r) ≤ (V + K) * (m + r * L) := by
    calc L * (K * r) = K * (r * L) := by ring
      _ ≤ (V + K) * (r * L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (V + K) * (m + r * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  by_cases hcase : |v x₀ - c| ≤ L * (K * r)
  · exact hcase.trans hKr
  have hcase := lt_of_not_ge hcase
  have hD0 : 0 ≤ |v x₀ - c| - L * (K * r) := by linarith
  have hDx : ∀ x ∈ section3GapSet Set.univ a Q ε R h ξ r,
      |v x₀ - c| - L * (K * r) ≤ |v x - c| := by
    intro x hx
    have h1 := hosc x hx
    have h2 := abs_sub_le (v x₀) (v x) c
    rw [abs_sub_comm (v x₀) (v x)] at h2
    linarith
  have hNN₂ : section3GapSet Set.univ a Q ε R h ξ r ⊆
      section3GapSet Set.univ a Q ε R h ξ (2 * r) := by
    rintro x ⟨-, h1, h2, h3, h4⟩
    exact ⟨trivial, h1, h2, h3, by linarith⟩
  have hpos : 0 < volume (section3GapSet Set.univ a Q ε R h ξ r) :=
    hNopen.measure_pos volume ⟨x₀, hx₀N⟩
  have hfin : volume (section3GapSet Set.univ a Q ε R h ξ (2 * r)) < ∞ :=
    (measure_mono (section5_uh_gapSet_subset_closedBall a Q hg hc₂ hε ξ (2 * r))).trans_lt
      measure_closedBall_lt_top
  have hvol := section5_uh_patch_volume_le hc₁ hc₂ hε hεR a Q hg hξ2
  rw [← hVdef] at hvol
  have hDV := section5_uh_avg_lower hNopen.measurableSet hNN₂ hpos hfin hV1 hvol hm0 hD0 hDx havg
  have e1 : 0 ≤ V * r * L := by positivity
  have e2 : 0 ≤ K * m := by positivity
  linarith

end PaperFormalization.Internal
