module

public import PaperFormalization.Internal.Section8StatementsHelpers
public import PaperFormalization.Internal.Section5UHVerticalAffine
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! # The variable Lemma 5.5 thin branch: the vertical affine datum with face coefficients `Γᵢ(t)`

Variable analogue of the Section 5 `section5_vertical_affine_datum`. With `S = ε + Γ₀(0) + Γ₁(0)`,
`bₙ = (g₀(0) − g₁(0))/S` and `A = g₀(0) − bₙ(ε/2 + Γ₀(0))`, the affine bridge datum
`gNewᵢ(t) = gᵢ(t) − A − bₙ(±ε/2 + hᵢ(t)) − Γᵢ(t)(±bₙ)/√(1 + |∇hᵢ(t)|²)` vanishes at `0`, `|A| ≤ 3K`,
`|bₙ| ≤ K/γ₀`, and `‖gNewᵢ‖_{C^θ(B_R)} ≤ C_B K` with `C_B` after `(R, γ₀, Λ, θ, M)`.
Route: the Section 5 `section5_vertical_face_bound` with the constant `Λm = max Λ γ₀` in place of `γ` and
`ψ = Γᵢ/Λm · (1 + |∇hᵢ|²)^{-1/2}` (bounded by `1`, `(1 + Mᵢ)`-Lipschitz on the ball since `Γᵢ` is `Λ`-Lipschitz there
by the derivative bound of `s8FaceBonding`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- A face-bonding coefficient is `Λ`-Lipschitz on the ball (mean value inequality). -/
theorem section8_l55_facebond_lipschitz {d : ℕ} {R γ₀ Λ : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hFB : s8FaceBonding R γ₀ Λ Γ) (i : Fin 2) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖Γ i x - Γ i y‖ ≤ Λ * ‖x - y‖ := by
  intro x hx y hy
  obtain ⟨-, hcd, hder, -⟩ := hFB i
  have hdiff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ (Γ i) z := fun z hz =>
    (hcd.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le hdiff hder hy hx

theorem section8_l55_vertical_affine_datum {d : ℕ} {R γ₀ Λ : ℝ} {σ θ : ℝ≥0} {M : Fin 2 → ℝ}
    (hR : 0 < R) (hγ₀ : 0 < γ₀) (hθ : θ ≤ 1) (hM : ∀ i, 0 ≤ M i) :
    ∃ CB : ℝ, 0 < CB ∧ ∀ (ε K : ℝ), 0 < ε → 0 ≤ K →
    ∀ (h : Fin 2 → Section4.section4C2Graph d R) (g Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
    (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
    ∀ (A bₙ : ℝ), bₙ = (g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0) → A = g 0 0 - bₙ * (ε / 2 + Γ 0 0) →
    (∀ i, g i 0 - A - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val 0) -
      Γ i 0 * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val 0‖ ^ 2)) = 0) ∧
    |A| ≤ 3 * K ∧ |bₙ| ≤ K / γ₀ ∧
    ∀ i, section3HolderNorm θ (Metric.ball 0 R) (fun t => g i t - A -
      bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      Γ i t * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) ≤
        ENNReal.ofReal (CB * K) := by
  set Λm : ℝ := max Λ γ₀ with hΛm
  have hΛmγ : γ₀ ≤ Λm := le_max_right _ _
  have hΛΛm : Λ ≤ Λm := le_max_left _ _
  have hΛm0 : 0 < Λm := lt_of_lt_of_le hγ₀ hΛmγ
  set L : ℝ := (2 * R) ^ ((1 : ℝ) - θ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hMx : 0 ≤ M 0 + M 1 := add_nonneg (hM 0) (hM 1)
  have hρ : 1 ≤ Λm / γ₀ := by rw [le_div_iff₀ hγ₀]; linarith only [hΛmγ]
  refine ⟨(5 + (1 + (M 0 + M 1)) * ((1 / γ₀ + 1) * (1 + L))) * (3 * (Λm / γ₀)), by positivity, ?_⟩
  intro ε K hε hK h g Γ h0 hnorm hFB hgnorm A b hb hA
  have hz : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa using hR
  have hΓ0 : ∀ i, γ₀ ≤ Γ i 0 ∧ Γ i 0 ≤ Λ := fun i => (hFB i).1 0 hz
  have hS : 2 * γ₀ + ε ≤ ε + Γ 0 0 + Γ 1 0 := by linarith only [(hΓ0 0).1, (hΓ0 1).1]
  have hSpos : 0 < ε + Γ 0 0 + Γ 1 0 := by linarith only [hS, hγ₀, hε]
  have hbS : b * (ε + Γ 0 0 + Γ 1 0) = g 0 0 - g 1 0 := by rw [hb]; field_simp
  have hgb : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |g i x| ≤ K := by
    intro i x hx
    have := section5_supNorm_le (f := g i) hK (le_trans le_self_add (hgnorm i)) x hx
    simpa using this
  have hgH : ∀ i, section3HolderSeminorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K :=
    fun i => le_trans le_add_self (hgnorm i)
  have hg0 : ∀ i, |g i 0| ≤ K := fun i => hgb i 0 hz
  have hbSabs : |b| * (ε + Γ 0 0 + Γ 1 0) ≤ 2 * K := by
    rw [← abs_of_pos hSpos, ← abs_mul, hbS]
    have h1 := abs_le.1 (hg0 0)
    have h2 := abs_le.1 (hg0 1)
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  have hb0 := abs_nonneg b
  have hbabs : |b| ≤ K / γ₀ := by
    rw [le_div_iff₀ hγ₀]
    have := mul_le_mul_of_nonneg_left hS hb0
    nlinarith only [this, hbSabs, hb0, hε]
  have hAabs : |A| ≤ 3 * K := by
    rw [hA]
    have h1 := abs_le.1 (hg0 0)
    have hpos : 0 < ε / 2 + Γ 0 0 := by linarith only [(hΓ0 0).1, hγ₀, hε]
    have h2 : |b * (ε / 2 + Γ 0 0)| ≤ 2 * K := by
      rw [abs_mul, abs_of_pos hpos]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hb0) hbSabs
      linarith only [(hΓ0 1).1, hγ₀, hε]
    have h3 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith only [h1, h3]
  have hK' : 0 ≤ 3 * K * (Λm / γ₀) := by positivity
  have hKK' : K ≤ 3 * K * (Λm / γ₀) :=
    le_trans (by linarith only [hK]) (le_mul_of_one_le_right (by positivity) hρ)
  have hAK' : |A| ≤ 3 * K * (Λm / γ₀) := hAabs.trans (le_mul_of_one_le_right (by positivity) hρ)
  have hbK' : |b| * (2 * Λm + ε) ≤ 2 * (3 * K * (Λm / γ₀)) := by
    have e1 : (2 * Λm + ε) * γ₀ ≤ (ε + Γ 0 0 + Γ 1 0) * Λm := by
      have p1 := mul_le_mul_of_nonneg_left (sub_nonneg.2 hΛmγ) hε.le
      have p2 := mul_le_mul_of_nonneg_left (sub_nonneg.2 (hΓ0 0).1) hΛm0.le
      have p3 := mul_le_mul_of_nonneg_left (sub_nonneg.2 (hΓ0 1).1) hΛm0.le
      nlinarith only [p1, p2, p3]
    have e2 : |b| * (2 * Λm + ε) * γ₀ ≤ 2 * K * Λm := by
      calc |b| * (2 * Λm + ε) * γ₀ = |b| * ((2 * Λm + ε) * γ₀) := by ring
        _ ≤ |b| * ((ε + Γ 0 0 + Γ 1 0) * Λm) := mul_le_mul_of_nonneg_left e1 hb0
        _ = (|b| * (ε + Γ 0 0 + Γ 1 0)) * Λm := by ring
        _ ≤ 2 * K * Λm := mul_le_mul_of_nonneg_right hbSabs hΛm0.le
    have e3 : |b| * (2 * Λm + ε) ≤ 2 * K * Λm / γ₀ := by rw [le_div_iff₀ hγ₀]; exact e2
    calc |b| * (2 * Λm + ε) ≤ 2 * K * Λm / γ₀ := e3
      _ = 2 * K * (Λm / γ₀) := by ring
      _ ≤ 2 * (3 * K * (Λm / γ₀)) := by nlinarith only [hK, hρ]
  refine ⟨?_, hAabs, hbabs, ?_⟩
  · intro i
    have hd : fderiv ℝ (h i).val 0 = 0 := ((h0 i).2).fderiv
    have h00 := (h0 i).1
    simp only [h00, hd, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, div_one]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      subst hi
      rw [hA]; ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      obtain rfl : i = 1 := by revert hi; fin_cases i <;> simp
      rw [hA]; linear_combination hbS
  · intro i
    classical
    obtain ⟨hb0', hb1', hb2'⟩ := section5_c2_bounds (h i) (hM i) (hnorm i)
    have lip := section5_c2_lipschitz (h i) hb1' hb2'
    have hMi : 0 ≤ 1 + M i := by linarith only [hM i]
    have hMix : 1 + M i ≤ 1 + (M 0 + M 1) := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; linarith only [hM 1]
      · simp only [Fin.mk_one, Fin.isValue]; linarith only [hM 0]
    have hHh := section5_holderWith_of_lipschitz (θ := θ) hR hθ (F := (h i).val) hMi
      (fun x hx y hy => (lip x hx y hy).1.trans
        (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _)))
    obtain ⟨ψ, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ψ = fun t =>
        if t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R then
          Γ i t / Λm * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) else 0 := ⟨_, rfl⟩
    have hsq : ∀ t, 1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) := fun t => by
      apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg ‖fderiv ℝ (h i).val t‖]
    have hinv : ∀ t, 0 < 1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) ∧
        1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) ≤ 1 := fun t =>
      ⟨by have := hsq t; positivity, div_le_one_of_le₀ (hsq t) (by linarith only [hsq t])⟩
    have hΓb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, 0 ≤ Γ i t ∧ Γ i t ≤ Λm := fun t ht =>
      ⟨hγ₀.le.trans ((hFB i).1 t ht).1, ((hFB i).1 t ht).2.trans hΛΛm⟩
    have hψ1 : ∀ t, |ψ t| ≤ 1 := by
      intro t
      simp only [hψ]
      split_ifs with ht
      · obtain ⟨p0, p1⟩ := hΓb t ht
        obtain ⟨q0, q1⟩ := hinv t
        rw [abs_of_nonneg (by positivity)]
        have : Γ i t / Λm ≤ 1 := by rw [div_le_one hΛm0]; exact p1
        calc Γ i t / Λm * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) ≤ 1 * 1 :=
              mul_le_mul this q1 q0.le zero_le_one
          _ = 1 := one_mul 1
      · simp
    have hΓlip := section8_l55_facebond_lipschitz hFB i
    have hψH := section5_holderWith_of_lipschitz (θ := θ) hR hθ (F := ψ) hMi (fun x hx y hy => by
      simp only [hψ, ite_eq_left hx, ite_eq_left hy]
      set p := 1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val x‖ ^ 2)
      set q := 1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val y‖ ^ 2)
      have hpq : |p - q| ≤ M i * ‖x - y‖ := by
        have := section5_psi_lipschitz ‖fderiv ℝ (h i).val x‖ ‖fderiv ℝ (h i).val y‖
        exact this.trans ((abs_norm_sub_norm_le _ _).trans (lip x hx y hy).2)
      have hΓxy : |Γ i x - Γ i y| ≤ Λ * ‖x - y‖ := by
        have := hΓlip x hx y hy
        rwa [Real.norm_eq_abs] at this
      obtain ⟨p0, p1⟩ := hinv x
      obtain ⟨gy0, gy1⟩ := hΓb y hy
      have e : Γ i x / Λm * p - Γ i y / Λm * q = ((Γ i x - Γ i y) * p + Γ i y * (p - q)) / Λm := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
        congr 1
        ring
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hΛm0, div_le_iff₀ hΛm0]
      have t1 : |(Γ i x - Γ i y) * p| ≤ Λm * ‖x - y‖ := by
        rw [abs_mul, abs_of_pos p0]
        calc |Γ i x - Γ i y| * p ≤ (Λ * ‖x - y‖) * 1 :=
              mul_le_mul hΓxy p1 p0.le ((abs_nonneg _).trans hΓxy)
          _ ≤ Λm * ‖x - y‖ := by nlinarith only [hΛΛm, norm_nonneg (x - y)]
      have t2 : |Γ i y * (p - q)| ≤ Λm * (M i * ‖x - y‖) := by
        rw [abs_mul, abs_of_nonneg gy0]
        exact mul_le_mul gy1 hpq (abs_nonneg _) hΛm0.le
      have t3 := abs_add_le ((Γ i x - Γ i y) * p) (Γ i y * (p - q))
      nlinarith only [t1, t2, t3])
    have hfb := section5_vertical_face_bound (R := R) (θ := θ) (γ := Λm) (K := 3 * K * (Λm / γ₀))
      (Mi := 1 + M i) (Mx := 1 + (M 0 + M 1)) (L := L) hθ hγ₀ hΛmγ hε hK' hMi hMix hL0
      (s := if i = 0 then ε / 2 else -ε / 2) (σi := if i = 0 then b else -b)
      (by split_ifs <;> simp [abs_of_pos hε, abs_div, abs_neg]) (by split_ifs <;> simp) hbK' hAK'
      (g i) (h i).val ψ (fun x hx => (hgb i x hx).trans hKK') ((hgH i).trans (ENNReal.ofReal_le_ofReal hKK'))
      (fun x hx => (hb0' x hx).trans (by linarith only)) hHh hψ1 hψH hΛm0
    have hcongr : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        g i t - A - b * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
          Γ i t * ((if i = 0 then b else -b) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) =
        g i t - A - b * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
          Λm * (if i = 0 then b else -b) * ψ t := by
      intro t ht
      have hψt : ψ t = Γ i t / Λm * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) := by
        simp only [hψ, ite_eq_left ht]
      rw [hψt]
      have e : Λm * (if i = 0 then b else -b) * (Γ i t / Λm * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) =
          Λm / Λm * (Γ i t * ((if i = 0 then b else -b) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) := by
        ring
      rw [e, div_self hΛm0.ne', one_mul]
    rw [section3HolderNorm_eq_sum, section5_incl_supNorm_congr hcongr,
      section5_incl_holderSeminorm_congr θ hcongr, ← section3HolderNorm_eq_sum]
    refine hfb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end PaperFormalization.Internal

end
