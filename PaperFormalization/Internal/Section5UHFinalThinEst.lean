module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section5UHFinalThinAux
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.Section3AffineGeometry
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 5.5, thin branch: elementary estimates of the reduced unknown

* `section5_uh_final_gap_snd_le`: on the gap chart, `|(Q (x - a)).2| ≤ ε/2 + c₂ R²`.
* `section5_uh_final_affine_abs_le`: `|v - (A + b z)| ≤ K₀ + c K₀ + B Z` from bounds on each term.
* `section5_uh_final_thin_holder`: the `C^β` norm of `v = V + A + b (Q (x - a)).2` on a set of diameter `≤ D`
  from the `C^{β_A}` seminorm of `V` on a larger set (affine add-back and exponent lowering). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_uh_final_gap_snd_le {n : ℕ} {R₀ c₁ c₂ ε : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgeo : section3_graph_geometry R₀ c₁ c₂ h) (hc₂ : 0 < c₂) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ section3GapSet Set.univ a Q ε R₀ h 0 R₀) :
    |(Q (x - a)).snd| ≤ ε / 2 + c₂ * R₀ ^ 2 := by
  obtain ⟨-, hxR, hxlo, hxhi, -⟩ := hx
  have hball : (Q (x - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    mem_ball_zero_iff.mpr hxR
  have hh0 := section3_graph_value_quadratic_bound hgeo hc₂ (i := 0) hball
  have hh1 := section3_graph_value_quadratic_bound hgeo hc₂ (i := 1) hball
  have hnorm2 : ‖(Q (x - a)).fst‖ ^ 2 ≤ R₀ ^ 2 := by
    have := norm_nonneg (Q (x - a)).fst
    nlinarith
  have hcn : c₂ * ‖(Q (x - a)).fst‖ ^ 2 ≤ c₂ * R₀ ^ 2 := mul_le_mul_of_nonneg_left hnorm2 hc₂.le
  rw [abs_le] at hh0 hh1 ⊢
  constructor
  · linarith only [hh1.1, hxlo, hcn]
  · linarith only [hh0.2, hxhi, hcn]

theorem section5_uh_final_affine_abs_le {v A b z K₀ c Bb Zm : ℝ} (hv : |v| ≤ K₀) (hA : |A| ≤ c * K₀)
    (hb : |b| ≤ Bb) (hz : |z| ≤ Zm) :
    |v - (A + b * z)| ≤ K₀ + c * K₀ + Bb * Zm := by
  have h1 : |v - (A + b * z)| ≤ |v| + |A + b * z| := section5_incl_abs_sub_le v (A + b * z)
  have h2 : |A + b * z| ≤ |A| + |b * z| := abs_add_le A (b * z)
  have h3 : |b * z| ≤ Bb * Zm := by
    rw [abs_mul]
    exact mul_le_mul hb hz (abs_nonneg z) ((abs_nonneg b).trans hb)
  linarith only [h1, h2, h3, hv, hA]

theorem section5_uh_final_thin_holder {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T) {v V : EuclideanSpace ℝ (Fin n) → ℝ}
    {A b : ℝ} (hVeq : ∀ x, V x = v x - (A + b * (Q (x - a)).snd))
    {β βA : ℝ≥0} (hββA : β ≤ βA) (hβA1 : βA ≤ 1) {Dm L Bb K₀ : ℝ} (hDm : 1 ≤ Dm)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ Dm) (hL : 0 ≤ L)
    (hV : section3HolderSeminorm βA T V ≤ ENNReal.ofReal L) (hb : |b| ≤ Bb) (hK₀ : 0 ≤ K₀)
    (hv : ∀ x ∈ S, |v x| ≤ K₀) :
    section3HolderNorm β S v ≤ ENNReal.ofReal (K₀ + Dm * (L + Bb * Dm)) := by
  have hBb : 0 ≤ Bb := (abs_nonneg b).trans hb
  have hDm0 : 0 ≤ Dm := by linarith only [hDm]
  have hLB : 0 ≤ L + Bb * Dm := add_nonneg hL (mul_nonneg hBb hDm0)
  have hVpairs := section5_incl_pairs_of_holderSeminorm_le βA T V L hL hV
  have hsemi_v : section3HolderSeminorm βA S v ≤ ENNReal.ofReal (L + Bb * Dm) := by
    refine section5_incl_holderSeminorm_le_of_pairs βA S v _ hLB ?_
    intro x hx y hy
    have hvert := section5_uh_final_vertical_seminorm βA hβA1 hDm a Q S hdiam (b := b) x hx y hy
    have hVxy := hVpairs x (hST hx) y (hST hy)
    have hsplit : v x - v y = (V x - V y) + (b * (Q (x - a)).snd - b * (Q (y - a)).snd) := by
      rw [hVeq, hVeq]; ring
    have hpow := Real.rpow_nonneg (norm_nonneg (x - y)) (βA : ℝ)
    have hb' : |b| * Dm ≤ Bb * Dm := mul_le_mul_of_nonneg_right hb hDm0
    have hbp := mul_le_mul_of_nonneg_right hb' hpow
    have hadd := abs_add_le (V x - V y) (b * (Q (x - a)).snd - b * (Q (y - a)).snd)
    have hexp : (L + Bb * Dm) * ‖x - y‖ ^ (βA : ℝ) =
        L * ‖x - y‖ ^ (βA : ℝ) + Bb * Dm * ‖x - y‖ ^ (βA : ℝ) := by ring
    rw [hsplit]
    linarith only [hadd, hVxy, hvert, hbp, hexp]
  have hsemi_β := section5_uh_final_seminorm_lower hββA hβA1 hLB hDm hdiam hsemi_v
  have hsup_v : section3SupNorm S v ≤ ENNReal.ofReal K₀ := by
    unfold section3SupNorm
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact hv x x.2
  rw [section3HolderNorm_eq_sum, ENNReal.ofReal_add hK₀ (mul_nonneg hDm0 hLB)]
  exact add_le_add hsup_v hsemi_β

end PaperFormalization.Internal

end
