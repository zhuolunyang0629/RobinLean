module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.Section5UHGapPaths
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! # Lemma 5.5, thin branch: elementary Hölder helpers

* `section5_uh_final_rpow_lower`: `r^β ≤ D r^{β'}` for `0 ≤ r ≤ D`, `1 ≤ D`, `β' ≤ β ≤ 1`.
* `section5_uh_final_seminorm_lower`: lowering a Hölder seminorm on a set of diameter `≤ D`.
* `section5_uh_final_face_datum`: the `C^θ` norm of `t ↦ vM(a + Q⁻¹(t, s + hh t))` on a ball.
* `section5_uh_final_vertical_seminorm`: the `C^β` seminorm of `x ↦ b · (Q (x - a)).2`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_uh_final_rpow_lower {r Dm : ℝ} {β β' : ℝ≥0} (hr : 0 ≤ r) (hrD : r ≤ Dm)
    (hDm : 1 ≤ Dm) (hβ' : β' ≤ β) (hβ1 : β ≤ 1) :
    r ^ (β : ℝ) ≤ Dm * r ^ (β' : ℝ) := by
  have hb' : (0 : ℝ) ≤ β' := β'.2
  have hbb : (β' : ℝ) ≤ β := by exact_mod_cast hβ'
  have hb1 : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  rcases le_or_gt r 1 with h1 | h1
  · calc r ^ (β : ℝ) ≤ r ^ (β' : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hr h1 hb' hbb
      _ ≤ Dm * r ^ (β' : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hr _) hDm
  · have hr0 : 0 < r := by linarith
    have hsplit : r ^ (β : ℝ) = r ^ (β' : ℝ) * r ^ ((β : ℝ) - β') := by
      rw [← Real.rpow_add hr0]
      ring_nf
    have h2 : r ^ ((β : ℝ) - β') ≤ r := by
      calc r ^ ((β : ℝ) - β') ≤ r ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
        _ = r := Real.rpow_one r
    rw [hsplit, mul_comm Dm]
    exact mul_le_mul_of_nonneg_left (h2.trans hrD) (Real.rpow_nonneg hr _)

theorem section5_uh_final_seminorm_lower {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {β β' : ℝ≥0} (hβ' : β' ≤ β) (hβ1 : β ≤ 1) {L Dm : ℝ}
    (hL : 0 ≤ L) (hDm : 1 ≤ Dm) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ Dm)
    (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal L) :
    section3HolderSeminorm β' S f ≤ ENNReal.ofReal (Dm * L) := by
  have hp := section5_incl_pairs_of_holderSeminorm_le β S f L hL hf
  refine section5_incl_holderSeminorm_le_of_pairs β' S f (Dm * L) (by positivity) ?_
  intro x hx y hy
  refine (hp x hx y hy).trans ?_
  have key := section5_uh_final_rpow_lower (norm_nonneg (x - y)) (hdiam x hx y hy) hDm hβ' hβ1
  calc L * ‖x - y‖ ^ (β : ℝ) ≤ L * (Dm * ‖x - y‖ ^ (β' : ℝ)) := mul_le_mul_of_nonneg_left key hL
    _ = Dm * L * ‖x - y‖ ^ (β' : ℝ) := by ring

theorem section5_uh_final_face_datum {n : ℕ} (θ : ℝ≥0) (hθ1 : θ ≤ 1) {R c₂ K₀ L s : ℝ}
    (hc₂ : 0 ≤ c₂) (hK₀ : 0 ≤ K₀) (hL : 0 ≤ L) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (hh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hlip : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |hh t - hh t'| ≤ c₂ * ‖t - t'‖)
    (T : Set (EuclideanSpace ℝ (Fin n))) (vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (hmem : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      a + Q.symm (WithLp.toLp 2 (t, s + hh t)) ∈ T)
    (hsup : ∀ x ∈ T, |vM x| ≤ K₀)
    (hpairs : ∀ x ∈ T, ∀ y ∈ T, |vM x - vM y| ≤ L * ‖x - y‖ ^ (θ : ℝ)) :
    section3HolderNorm θ (Metric.ball 0 R) (fun t => vM (a + Q.symm (WithLp.toLp 2 (t, s + hh t)))) ≤
      ENNReal.ofReal (K₀ + L * (1 + c₂)) := by
  rw [ENNReal.ofReal_add hK₀ (by positivity)]
  show section3SupNorm _ _ + section3HolderSeminorm θ _ _ ≤ _
  refine add_le_add ?_ ?_
  · unfold section3SupNorm
    refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact hsup _ (hmem t t.2)
  · refine section5_incl_holderSeminorm_le_of_pairs θ _ _ _ (by positivity) ?_
    intro t ht t' ht'
    refine (hpairs _ (hmem t ht) _ (hmem t' ht')).trans ?_
    have hdist : ‖a + Q.symm (WithLp.toLp 2 (t, s + hh t)) - (a + Q.symm (WithLp.toLp 2 (t', s + hh t')))‖
        ≤ (1 + c₂) * ‖t - t'‖ := by
      rw [add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub,
        Prod.mk_sub_mk]
      refine (section5_uh_toLp_norm_le _ _).trans ?_
      have := hlip t ht t' ht'
      rw [show s + hh t - (s + hh t') = hh t - hh t' by ring]
      nlinarith [norm_nonneg (t - t')]
    have hθ0 : (0 : ℝ) ≤ θ := θ.2
    have h1 : (1 : ℝ) ≤ 1 + c₂ := by linarith
    calc L * ‖a + Q.symm (WithLp.toLp 2 (t, s + hh t)) - (a + Q.symm (WithLp.toLp 2 (t', s + hh t')))‖ ^ (θ : ℝ)
        ≤ L * ((1 + c₂) * ‖t - t'‖) ^ (θ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hθ0) hL
      _ = L * ((1 + c₂) ^ (θ : ℝ) * ‖t - t'‖ ^ (θ : ℝ)) := by
          rw [Real.mul_rpow (by linarith) (norm_nonneg _)]
      _ ≤ L * ((1 + c₂) * ‖t - t'‖ ^ (θ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hL
          calc (1 + c₂) ^ (θ : ℝ) ≤ (1 + c₂) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hθ1)
            _ = 1 + c₂ := Real.rpow_one _
      _ = L * (1 + c₂) * ‖t - t'‖ ^ (θ : ℝ) := by ring

theorem section5_uh_final_vertical_seminorm {n : ℕ} (β : ℝ≥0) (hβ1 : β ≤ 1) {b Dm : ℝ}
    (hDm : 1 ≤ Dm) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ Dm) :
    ∀ x ∈ S, ∀ y ∈ S, |b * (Q (x - a)).snd - b * (Q (y - a)).snd| ≤ (|b| * Dm) * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have hsnd : |(Q (x - a)).snd - (Q (y - a)).snd| ≤ ‖x - y‖ := by
    have h1 : (Q (x - a)).snd - (Q (y - a)).snd = (Q (x - a) - Q (y - a)).snd := by
      rw [WithLp.sub_snd]
    have h2 : Q (x - a) - Q (y - a) = Q (x - y) := by
      rw [← map_sub]
      congr 1
      abel
    rw [h1, h2, ← Real.norm_eq_abs]
    exact (WithLp.norm_snd_le _ _).trans (LinearIsometryEquiv.norm_map Q _).le
  have key := section5_uh_final_rpow_lower (β' := β) (β := 1) (norm_nonneg (x - y))
    (hdiam x hx y hy) hDm hβ1 le_rfl
  rw [NNReal.coe_one, Real.rpow_one] at key
  rw [← mul_sub, abs_mul]
  calc |b| * |(Q (x - a)).snd - (Q (y - a)).snd| ≤ |b| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hsnd (abs_nonneg b)
    _ ≤ |b| * (Dm * ‖x - y‖ ^ (β : ℝ)) := mul_le_mul_of_nonneg_left key (abs_nonneg b)
    _ = |b| * Dm * ‖x - y‖ ^ (β : ℝ) := by ring

end PaperFormalization.Internal

end
