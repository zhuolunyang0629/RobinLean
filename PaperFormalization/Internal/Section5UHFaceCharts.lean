module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import PaperFormalization.Internal.NormCharacterization
import PaperFormalization.Internal.Section5UHContactChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.5, face step: uniform graph charts of a compact `C^{2,σ}` boundary

From the `C^{2,σ}` charts `hB_c2σ` of a bounded open set `B` we extract, by compactness of `∂B` and the
Lebesgue number lemma, a radius `ρ` and a slope bound `L` such that every ball `B(b, ρ)`, `b ∈ ∂B`, lies in
the inner half of one chart cylinder (horizontal radius `rh`, vertical radius `rv`) whose graph has slope
`≤ L` and height `< rv / 4`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- Chart data at `b` for the set `B`, with slope bound `L` and Lebesgue radius `ρ`. -/
def section5_uh_face_chart (B : Set (EuclideanSpace ℝ (Fin n))) (L ρ : ℝ) (b c : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ) : Prop :=
  0 < rh ∧ 0 < rv ∧
  (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh,
    DifferentiableAt ℝ q y ∧ ‖fderiv ℝ q y‖ ≤ L) ∧
  (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh, |q y| < rv / 4) ∧
  (∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < rh → |z| < rv →
    (c + R.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ q y < z)) ∧
  (∀ p ∈ Metric.ball b ρ, ‖(R (p - c)).fst‖ < rh / 2 ∧ |(R (p - c)).snd| < rv / 2)

/-- A finite extended sup norm gives a pointwise bound (copy of `section5_sup_bound_of_lt_top`). -/
theorem section5_uh_face_sup_bound_of_lt_top {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (h : Section3.section3SupNorm S f < ⊤) : ∃ K : ℝ≥0, ∀ x ∈ S, ‖f x‖₊ ≤ K := by
  refine ⟨(Section3.section3SupNorm S f).toNNReal, fun x hx => ?_⟩
  have : ENNReal.ofReal ‖f x‖ ≤ Section3.section3SupNorm S f :=
    le_iSup (fun x : S => ENNReal.ofReal ‖f x‖) ⟨x, hx⟩
  refine ENNReal.le_toNNReal_of_coe_le ?_ h.ne
  rw [ofReal_norm] at this
  exact this

/-- One `C^{2,σ}` chart, shrunk horizontally: slope bound and height `< r / 4`. -/
theorem section5_uh_face_chart_shrink (σ : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (q : Section4.section4C2Graph (n - 1) r) (hq0 : q.val 0 = 0)
    (hqn : Section4.section4C2HolderNorm σ q < ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ rh : ℝ, 0 < rh ∧ rh ≤ r ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh,
        DifferentiableAt ℝ q.val y ∧ ‖fderiv ℝ q.val y‖ ≤ L) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh, |q.val y| < r / 4) := by
  have hsup := section5_uh_face_sup_bound_of_lt_top _ _
    ((section4C2HolderNorm_second_le σ q).trans_lt hqn)
  have hK : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ q.val y‖ ≤ hsup.choose :=
    fun y hy => by exact_mod_cast hsup.choose_spec y hy
  have hdiff : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, DifferentiableAt ℝ q.val y :=
    fun y hy => (q.2.differentiableOn two_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  set L : ℝ := (hsup.choose : ℝ) with hL
  have hL0 : 0 ≤ L := hsup.choose.2
  have hpos : 0 < 4 * (L + 1) := by positivity
  refine ⟨L, hL0, r / (4 * (L + 1)), div_pos hr hpos, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]; nlinarith
  · have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (r / (4 * (L + 1))) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball (by rw [div_le_iff₀ hpos]; nlinarith)
    exact fun y hy => ⟨hdiff y (hsub hy), hK y (hsub hy)⟩
  · intro y hy
    have hlip := (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r).norm_image_sub_le_of_norm_fderiv_le
      hdiff hK (Metric.mem_ball_self hr)
      (Metric.ball_subset_ball (by rw [div_le_iff₀ hpos]; nlinarith) hy)
    rw [hq0, sub_zero, sub_zero, Real.norm_eq_abs] at hlip
    have hy' : ‖y‖ < r / (4 * (L + 1)) := by simpa using hy
    have h1 : L * ‖y‖ ≤ L * (r / (4 * (L + 1))) := mul_le_mul_of_nonneg_left hy'.le hL0
    have h2 : L * (r / (4 * (L + 1))) < r / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith

/-- Uniform charts: a Lebesgue radius `ρ` and a slope bound `L` for all of `∂B`. -/
theorem section5_uh_face_chart_cover (σ : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin n)))
    (hB : Bornology.IsBounded B)
    (hB_c2σ : ∀ x ∈ frontier B,
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ q.val y < z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ b ∈ frontier B, ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart B L ρ b c R q rh rv := by
  have hloc : ∀ x ∈ frontier B, ∃ L : ℝ, 0 ≤ L ∧
      ∃ (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), 0 < rh ∧ 0 < rv ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh,
        DifferentiableAt ℝ q y ∧ ‖fderiv ℝ q y‖ ≤ L) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) rh, |q y| < rv / 4) ∧
      (∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < rh → |z| < rv →
        (x + R.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ q y < z)) := by
    intro x hx
    obtain ⟨r, hr, Qx, q, hq0, hqn, hiff⟩ := hB_c2σ x hx
    obtain ⟨L, hL0, rh, hrh, hrhr, hd, hht⟩ := section5_uh_face_chart_shrink σ hr q hq0 hqn
    exact ⟨L, hL0, Qx, q.val, rh, r, hrh, hr, hd, hht, fun y z hy hz => hiff y z (hy.trans_le hrhr) hz⟩
  choose L hL0 R q rh rv hrh hrv hd hht hiff using hloc
  let V : frontier B → Set (EuclideanSpace ℝ (Fin n)) := fun x =>
    {p | ‖(R x.1 x.2 (p - x.1)).fst‖ < rh x.1 x.2 / 2 ∧ |(R x.1 x.2 (p - x.1)).snd| < rv x.1 x.2 / 2}
  have hVo : ∀ x, IsOpen (V x) := fun x =>
    (isOpen_lt ((section5CFst (R x.1 x.2)).continuous.comp (continuous_id.sub continuous_const)).norm
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((section5CSnd (R x.1 x.2)).continuous.comp
      (continuous_id.sub continuous_const))) continuous_const)
  have hxV : ∀ x : frontier B, x.1 ∈ V x := fun x => by
    have h0 : x.1 - x.1 = 0 := sub_self _
    refine ⟨?_, ?_⟩ <;>
      simp only [h0, map_zero, WithLp.zero_fst, WithLp.zero_snd, norm_zero, abs_zero]
    · exact half_pos (hrh x.1 x.2)
    · exact half_pos (hrv x.1 x.2)
  have hcpt : IsCompact (frontier B) :=
    hB.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover V hVo
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩)
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric hcpt (c := fun i : t => V i.1)
    (fun i => hVo _) (by
      intro x hx
      have h := ht hx
      simp only [Set.mem_iUnion] at h
      obtain ⟨i, hi, hxi⟩ := h
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  refine ⟨ρ, hρ, ∑ i ∈ t, L i.1 i.2, Finset.sum_nonneg fun i _ => hL0 _ _, ?_⟩
  intro b hb
  obtain ⟨⟨i, hi⟩, hball⟩ := hleb b hb
  refine ⟨i.1, R i.1 i.2, q i.1 i.2, rh i.1 i.2, rv i.1 i.2, hrh _ _, hrv _ _, fun y hy =>
    ⟨(hd _ _ y hy).1, (hd _ _ y hy).2.trans
      (Finset.single_le_sum (f := fun j : frontier B => L j.1 j.2) (fun j _ => hL0 _ _) hi)⟩,
    hht _ _, hiff _ _, fun p hp => hball hp⟩

end PaperFormalization.Internal
