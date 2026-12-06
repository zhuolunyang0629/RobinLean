module

public import PaperFormalization.Internal.Section5UHStatementsB10B11
public import PaperFormalization.Internal.Section5UHGapPathIncrement
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Section 5 (Lemma 5.5): β-uniform Hölder bound on the gap

`section5_gap_holder_of_weighted_gradient` proves `section5_gap_holder_of_weighted_gradient_statement`.
Far pairs (`4‖x - y‖² ≥ ε + ‖t_x‖²`, with `t_x` the larger weight) use the amplitude bound; close
pairs use the flattened straight path of `section5_uh_gap_path_increment`, along which the weight
`ε + ‖t‖²` stays above a quarter of its value at `x`. No dyadic sum is used, so the constant does
not depend on `β`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- `(d²)^(e/2) = d^e` for `d ≥ 0`. -/
theorem section5_uh_sq_rpow {d : ℝ} (hd : 0 ≤ d) (e : ℝ) : (d ^ 2) ^ (e / 2) = d ^ e := by
  rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd]
  congr 1
  push_cast
  ring

/-- `q ≤ 4 d²` gives `q^(β/2) ≤ 2 d^β` for `β ∈ [0, 1]`. -/
theorem section5_uh_far_rpow {q d β : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hqd : q ≤ 4 * d ^ 2) : q ^ (β / 2) ≤ 2 * d ^ β := by
  have h2 : (2 : ℝ) ^ β ≤ 2 := by
    calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
      _ = 2 := Real.rpow_one 2
  calc q ^ (β / 2) ≤ ((2 * d) ^ 2) ^ (β / 2) :=
        Real.rpow_le_rpow hq (by linarith) (by linarith)
    _ = (2 * d) ^ β := section5_uh_sq_rpow (by positivity) β
    _ = 2 ^ β * d ^ β := Real.mul_rpow (by norm_num) hd
    _ ≤ 2 * d ^ β := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd β)

/-- A real all-pairs Hölder inequality bounds the Hölder seminorm. -/
theorem section5_uh_holderSeminorm_le {n : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ)) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M := by
  rw [section3HolderSeminorm_le_iff_all_pairs β S f M hM]
  intro x y
  have hxy : edist x y = ENNReal.ofReal ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := by
    rw [edist_dist, Subtype.dist_eq, dist_eq_norm]
  rw [edist_dist, Real.dist_eq, hxy,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hf x x.2 y y.2)

theorem section5_gap_holder_of_weighted_gradient :
    section5_gap_holder_of_weighted_gradient_statement := by
  intro n R c₁ c₂ hR hc₁ hc₂
  have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (1 + 6 * c₂) / min 1 c₁ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; positivity
  have hΛm : Λ * min 1 c₁ = 1 + 6 * c₂ := by rw [hΛdef]; exact div_mul_cancel₀ _ hm.ne'
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (1 + 3 * c₂) * (1 + Λ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨4 + K, by positivity, ?_⟩
  intro β _hβ0 hβ1 ε A c a Q h v hε hA hg
  dsimp only
  intro hvd hDv hamp
  have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1.le
  have hβ0' : (0 : ℝ) ≤ β := β.coe_nonneg
  have hcont : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hGopen := section5_uh_gap_set_isOpen a Q ε R h hcont 0 (R / 2)
  have hR4 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hsub : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 4),
      x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2) ∧
      (Q (x - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4) := by
    intro x hx
    refine ⟨⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by linarith [hx.2.2.2.2]⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.2.2.2
  have hord : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 4),
      ∀ y ∈ section3GapSet Set.univ a Q ε R h 0 (R / 4),
      ε + ‖(Q (y - a)).fst‖ ^ 2 ≤ ε + ‖(Q (x - a)).fst‖ ^ 2 →
      |v y - v x| ≤ (4 + K) * A * ‖y - x‖ ^ (β : ℝ) := by
    intro x hx y hy hxy
    obtain ⟨hxG, hxB⟩ := hsub x hx
    obtain ⟨hyG, hyB⟩ := hsub y hy
    have hqx0 : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
    have hqy0 : 0 < ε + ‖(Q (y - a)).fst‖ ^ 2 := by positivity
    have hd0 : 0 ≤ ‖y - x‖ := norm_nonneg _
    have hQd : ‖Q (y - a) - Q (x - a)‖ = ‖y - x‖ := by
      rw [← map_sub, sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map]
    have hΔt : ‖(Q (y - a)).fst - (Q (x - a)).fst‖ ≤ ‖y - x‖ := by
      have h1 := WithLp.norm_fst_le (x := Q (y - a) - Q (x - a))
      rwa [WithLp.sub_fst, hQd] at h1
    have hΔs : |(Q (y - a)).snd - (Q (x - a)).snd| ≤ ‖y - x‖ := by
      have h1 := WithLp.norm_snd_le (x := Q (y - a) - Q (x - a))
      rwa [WithLp.sub_snd, hQd, Real.norm_eq_abs] at h1
    rcases le_or_gt (ε + ‖(Q (x - a)).fst‖ ^ 2) (4 * ‖y - x‖ ^ 2) with hfar | hclose
    · -- far pair: amplitude bound at both points
      have hax := hamp x hxG
      have hay := hamp y hyG
      have hpx := section5_uh_far_rpow hqx0.le hd0 hβ0' hβ1' hfar
      have hpy := section5_uh_far_rpow hqy0.le hd0 hβ0' hβ1' (hxy.trans hfar)
      have htri : |v y - v x| ≤ |v y - c| + |v x - c| := by
        have := abs_sub_le (v y) c (v x)
        rwa [abs_sub_comm c (v x)] at this
      have hKA : 0 ≤ K * A * ‖y - x‖ ^ (β : ℝ) := by positivity
      calc |v y - v x| ≤ |v y - c| + |v x - c| := htri
        _ ≤ A * (2 * ‖y - x‖ ^ (β : ℝ)) + A * (2 * ‖y - x‖ ^ (β : ℝ)) :=
          add_le_add (hay.trans (mul_le_mul_of_nonneg_left hpy hA))
            (hax.trans (mul_le_mul_of_nonneg_left hpx hA))
        _ ≤ (4 + K) * A * ‖y - x‖ ^ (β : ℝ) := by linarith
    · -- close pair: flattened straight path
      rcases hd0.eq_or_lt with hd00 | hdpos
      · have hyx : y = x := sub_eq_zero.mp (norm_eq_zero.mp hd00.symm)
        subst hyx
        simp only [sub_self, abs_zero]
        positivity
      set d := ‖y - x‖ with hd
      have hsegB : segment ℝ (Q (x - a)).fst (Q (y - a)).fst ⊆ Metric.ball 0 (R / 4) :=
        (convex_ball 0 (R / 4)).segment_subset hxB hyB
      have htseg : ∀ t ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst,
          ‖t - (Q (x - a)).fst‖ ≤ d :=
        fun t ht => (section5_uh_segment_norm_sub_le ht).trans hΔt
      have hd2 : 0 < d ^ 2 := by positivity
      have hL : 0 ≤ A * d ^ ((β : ℝ) - 1) := by positivity
      have hΛgoal : ∀ t ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst,
          ε + h 0 t - h 1 t ≤ Λ * (ε + h 0 (Q (x - a)).fst - h 1 (Q (x - a)).fst) := by
        intro t ht
        have htR : t ∈ Metric.ball 0 R := hR4 (hsegB ht)
        obtain ⟨hq0, hq0'⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 0) htR)
        obtain ⟨hq1, hq1'⟩ := abs_le.mp (section3_graph_value_quadratic_bound hg hc₂ (i := 1) htR)
        have hup := section5_uh_weight_upper (htseg t ht)
        have hlow := hg.2.1 _ (hR4 hxB)
        have hmq : min 1 c₁ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ≤
            ε + h 0 (Q (x - a)).fst - h 1 (Q (x - a)).fst := by
          have h1 : min 1 c₁ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_left 1 c₁) hε.le
          have h2 : min 1 c₁ * ‖(Q (x - a)).fst‖ ^ 2 ≤ c₁ * ‖(Q (x - a)).fst‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (by positivity)
          linarith
        have e1 : c₂ * ‖t‖ ^ 2 ≤ c₂ * (2 * ‖(Q (x - a)).fst‖ ^ 2 + 2 * d ^ 2) :=
          mul_le_mul_of_nonneg_left hup hc₂.le
        have e2 : c₂ * (4 * d ^ 2) ≤ c₂ * (ε + ‖(Q (x - a)).fst‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hclose.le hc₂.le
        have e3 : 0 ≤ c₂ * ε := by positivity
        have e4 : 0 ≤ c₂ * ‖(Q (x - a)).fst‖ ^ 2 := by positivity
        have e5 : 0 ≤ ‖(Q (x - a)).fst‖ ^ 2 := by positivity
        calc ε + h 0 t - h 1 t ≤ (1 + 6 * c₂) * (ε + ‖(Q (x - a)).fst‖ ^ 2) := by linarith
          _ = Λ * (min 1 c₁ * (ε + ‖(Q (x - a)).fst‖ ^ 2)) := by rw [← mul_assoc, hΛm]
          _ ≤ Λ * (ε + h 0 (Q (x - a)).fst - h 1 (Q (x - a)).fst) :=
            mul_le_mul_of_nonneg_left hmq hΛ0
      have hvgoal : ∀ z : EuclideanSpace ℝ (Fin n),
          (Q (z - a)).fst ∈ segment ℝ (Q (x - a)).fst (Q (y - a)).fst →
          -ε / 2 + h 1 (Q (z - a)).fst < (Q (z - a)).snd →
          (Q (z - a)).snd < ε / 2 + h 0 (Q (z - a)).fst →
          DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖ ≤ A * d ^ ((β : ℝ) - 1) := by
        intro z hz hz1 hz2
        have hzB := hsegB hz
        have hzG : z ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2) := by
          refine ⟨trivial, ?_, hz1, hz2, ?_⟩
          · have := Metric.mem_ball.mp (hR4 hzB)
            rwa [dist_zero_right] at this
          · have := Metric.mem_ball.mp hzB
            rw [dist_eq_norm] at this
            linarith
        refine ⟨(hvd z hzG).differentiableAt (hGopen.mem_nhds hzG), ?_⟩
        have hw := section5_uh_weight_lower hε.le (htseg _ hz) hclose
        have hqz : d ^ 2 ≤ ε + ‖(Q (z - a)).fst‖ ^ 2 := by linarith
        calc ‖fderiv ℝ v z‖ ≤ A * (ε + ‖(Q (z - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) :=
              hDv z hzG
          _ ≤ A * (d ^ 2) ^ (((β : ℝ) - 1) / 2) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hd2 hqz (by linarith)) hA
          _ = A * d ^ ((β : ℝ) - 1) := by rw [section5_uh_sq_rpow hd0]
      have hinc := section5_uh_gap_path_increment (Λ := Λ) (L := A * d ^ ((β : ℝ) - 1))
        hc₂ hε hL hg hc₁.le (hsegB.trans hR4) hx.2.2.1 hx.2.2.2.1 hy.2.2.1 hy.2.2.2.1
        hΛgoal hvgoal
      have hsum : (1 + 3 * c₂) * ‖(Q (y - a)).fst - (Q (x - a)).fst‖ +
          Λ * (|(Q (y - a)).snd - (Q (x - a)).snd| +
            3 * c₂ * ‖(Q (y - a)).fst - (Q (x - a)).fst‖) ≤ K * d := by
        have e1 := mul_le_mul_of_nonneg_left hΔt (by positivity : (0 : ℝ) ≤ 1 + 3 * c₂)
        have e2 : |(Q (y - a)).snd - (Q (x - a)).snd| +
            3 * c₂ * ‖(Q (y - a)).fst - (Q (x - a)).fst‖ ≤ (1 + 3 * c₂) * d := by
          linarith [mul_le_mul_of_nonneg_left hΔt hc₂.le]
        have e3 := mul_le_mul_of_nonneg_left e2 hΛ0
        rw [hKdef]
        linarith
      have hpow : d ^ ((β : ℝ) - 1) * d = d ^ (β : ℝ) := by
        rw [Real.rpow_sub_one hdpos.ne']
        exact div_mul_cancel₀ _ hdpos.ne'
      have hAd : 0 ≤ A * d ^ (β : ℝ) := by positivity
      calc |v y - v x| ≤ A * d ^ ((β : ℝ) - 1) * ((1 + 3 * c₂) *
            ‖(Q (y - a)).fst - (Q (x - a)).fst‖ + Λ * (|(Q (y - a)).snd - (Q (x - a)).snd| +
              3 * c₂ * ‖(Q (y - a)).fst - (Q (x - a)).fst‖)) := hinc
        _ ≤ A * d ^ ((β : ℝ) - 1) * (K * d) := mul_le_mul_of_nonneg_left hsum hL
        _ = K * A * (d ^ ((β : ℝ) - 1) * d) := by ring
        _ = K * A * d ^ (β : ℝ) := by rw [hpow]
        _ ≤ (4 + K) * A * d ^ (β : ℝ) := by linarith
  have hpair : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 4),
      ∀ y ∈ section3GapSet Set.univ a Q ε R h 0 (R / 4),
      |v x - v y| ≤ (4 + K) * A * ‖x - y‖ ^ (β : ℝ) := by
    intro x hx y hy
    rcases le_total (ε + ‖(Q (y - a)).fst‖ ^ 2) (ε + ‖(Q (x - a)).fst‖ ^ 2) with hxy | hxy
    · rw [abs_sub_comm, norm_sub_rev]
      exact hord x hx y hy hxy
    · exact hord y hy x hx hxy
  exact section5_uh_holderSeminorm_le β _ v ((4 + K) * A) (by positivity) hpair

end PaperFormalization.Internal
