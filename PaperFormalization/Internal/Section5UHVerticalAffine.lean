module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import PaperFormalization.Internal.Section5UHVerticalAffineLip

/-! # Section 5 (Lemma 5.5): vertical affine datum -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
theorem section5_vertical_face_bound {d : ℕ} {R γ₀ γ ε K Mi Mx L : ℝ} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hε : 0 < ε) (hK : 0 ≤ K) (hMi : 0 ≤ Mi)
    (hMx : Mi ≤ Mx) (hL : 0 ≤ L) {b s σi A : ℝ} (hs : |s| = ε / 2) (hσ : |σi| = |b|)
    (hb : |b| * (2 * γ + ε) ≤ 2 * K) (hA : |A| ≤ K)
    (g hh ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hgb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |g x| ≤ K)
    (hgH : Section3.section3HolderSeminorm θ (Metric.ball 0 R) g ≤ ENNReal.ofReal K)
    (hhb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |hh x| ≤ Mi)
    (hhH : HolderWith (Real.toNNReal (Mi * L)) θ
      (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => hh x))
    (hψ1 : ∀ t, |ψ t| ≤ 1)
    (hψH : HolderWith (Real.toNNReal (Mi * L)) θ
      (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => ψ x)) (hγpos : 0 < γ) :
    Section3.section3HolderNorm θ (Metric.ball 0 R)
      (fun t => g t - A - b * (s + hh t) - γ * σi * ψ t) ≤
      ENNReal.ofReal ((5 + Mx * ((1 / γ₀ + 1) * (1 + L))) * K) := by
  have hmL : 0 ≤ Mi * L := mul_nonneg hMi hL
  have hγb : γ * |b| ≤ K := by nlinarith [abs_nonneg b]
  have hbε : |b| * ε / 2 ≤ K := by nlinarith [abs_nonneg b]
  have hbγ₀ : |b| * γ₀ ≤ K := by nlinarith [abs_nonneg b]
  have hHh' : eHolderNorm θ (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => hh x) ≤
      ENNReal.ofReal (Mi * L) := hhH.eHolderNorm_le
  have hHψ' : eHolderNorm θ (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => ψ x) ≤
      ENNReal.ofReal (Mi * L) := hψH.eHolderNorm_le
  have hfun : (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R =>
        (fun t => g t - A - b * (s + hh t) - γ * σi * ψ t) x) =
      (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => g x) +
        (fun _ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => -A - b * s) +
        (-b) • (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => hh x) +
        (-(γ * σi)) • (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => ψ x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsem : Section3.section3HolderSeminorm θ (Metric.ball 0 R)
      (fun t => g t - A - b * (s + hh t) - γ * σi * ψ t) ≤
      ENNReal.ofReal (K + |b| * (Mi * L) + (γ * |σi|) * (Mi * L)) := by
    unfold Section3.section3HolderSeminorm
    have := section5_holder_combo (θ := θ)
      (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => g x)
      (fun x => hh x) (fun x => ψ x) (-A - b * s) (-b) (-(γ * σi)) K (Mi * L) hK
      hmL hgH hHh' hHψ'
    rw [← hfun, abs_neg, abs_neg, abs_mul, abs_of_pos hγpos] at this
    exact this
  have hsup : Section3.section3SupNorm (Metric.ball 0 R)
      (fun t => g t - A - b * (s + hh t) - γ * σi * ψ t) ≤
      ENNReal.ofReal (4 * K + |b| * Mi) := by
    unfold Section3.section3SupNorm
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have hx := x.2
    rw [Real.norm_eq_abs]
    have p1 := hgb x hx
    have p2 := hhb x hx
    have p3 : |b * (s + hh x)| ≤ |b| * (ε / 2) + |b| * Mi := by
      rw [abs_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [hs]; linarith
    have p4 : |γ * σi * ψ x| ≤ γ * |b| := by
      rw [abs_mul, abs_mul, abs_of_pos hγpos, hσ]
      calc γ * |b| * |ψ x| ≤ γ * |b| * 1 :=
            mul_le_mul_of_nonneg_left (hψ1 x) (by positivity)
        _ = γ * |b| := mul_one _
    have q1 := abs_sub (g x - A - b * (s + hh x)) (γ * σi * ψ x)
    have q2 := abs_sub (g x - A) (b * (s + hh x))
    have q3 := abs_sub (g x) A
    nlinarith [hA, p1, p3, p4, hbε, hγb]
  unfold Section3.section3HolderNorm
  have hu : |b| ≤ K * (1 / γ₀) := by
    rw [mul_one_div, le_div_iff₀ hγ₀]; exact hbγ₀
  have hγσ : γ * |σi| ≤ K := by rw [hσ]; exact hγb
  have hfin : (4 * K + |b| * Mi) + (K + |b| * (Mi * L) + (γ * |σi|) * (Mi * L)) ≤
      (5 + Mx * ((1 / γ₀ + 1) * (1 + L))) * K := by
    have hu0 : 0 ≤ 1 / γ₀ := by positivity
    have e1 : |b| * Mi ≤ K * (1 / γ₀) * Mi := mul_le_mul_of_nonneg_right hu hMi
    have e2 : |b| * (Mi * L) ≤ K * (1 / γ₀) * (Mi * L) := mul_le_mul_of_nonneg_right hu hmL
    have e3 : (γ * |σi|) * (Mi * L) ≤ K * (Mi * L) := mul_le_mul_of_nonneg_right hγσ hmL
    have hm0 : 0 ≤ Mx := hMi.trans hMx
    have e4 : Mi * (1 / γ₀ + 1 / γ₀ * L + L) ≤ Mx * ((1 / γ₀ + 1) * (1 + L)) := by
      calc Mi * (1 / γ₀ + 1 / γ₀ * L + L) ≤ Mx * (1 / γ₀ + 1 / γ₀ * L + L) :=
            mul_le_mul_of_nonneg_right hMx (by positivity)
        _ ≤ Mx * ((1 / γ₀ + 1) * (1 + L)) := by
            apply mul_le_mul_of_nonneg_left _ hm0; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e4 hK]
  calc _ ≤ ENNReal.ofReal (4 * K + |b| * Mi) +
        ENNReal.ofReal (K + |b| * (Mi * L) + (γ * |σi|) * (Mi * L)) := add_le_add hsup hsem
    _ = ENNReal.ofReal ((4 * K + |b| * Mi) + (K + |b| * (Mi * L) + (γ * |σi|) * (Mi * L))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

theorem section5_vertical_affine_datum : section5_vertical_affine_datum_statement := by
  intro d R γ₀ σ θ M hR hγ₀ hθ hM
  set L : ℝ := (2 * R) ^ ((1 : ℝ) - θ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hMx : 0 ≤ M 0 + M 1 := add_nonneg (hM 0) (hM 1)
  refine ⟨5 + (M 0 + M 1) * ((1 / γ₀ + 1) * (1 + L)), by positivity, ?_⟩
  intro γ ε K hγ hε hK h g h0 hnorm hgnorm A b gNew
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hden : 0 < 2 * γ + ε := by linarith
  have hgb : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |g i x| ≤ K := by
    intro i x hx
    have := section5_supNorm_le (f := g i) hK (le_trans le_self_add (hgnorm i)) x hx
    simpa using this
  have hgH : ∀ i, Section3.section3HolderSeminorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K :=
    fun i => le_trans le_add_self (hgnorm i)
  have hz : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa using hR
  have hg0 : ∀ i, |g i 0| ≤ K := fun i => hgb i 0 hz
  have hA : |A| ≤ K := by
    have h1 := abs_le.1 (hg0 0)
    have h2 := abs_le.1 (hg0 1)
    simp only [A]
    rw [abs_le]
    constructor <;> linarith
  have hb : |b| * (2 * γ + ε) ≤ 2 * K := by
    simp only [b]
    rw [abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne']
    have h1 := abs_le.1 (hg0 0)
    have h2 := abs_le.1 (hg0 1)
    rw [abs_le]
    constructor <;> linarith
  have hγb : γ * |b| ≤ K := by nlinarith [abs_nonneg b]
  refine ⟨?_, hA, by simpa using hγb, ?_⟩
  · intro i
    have hd : fderiv ℝ (h i).val 0 = 0 := ((h0 i).2).fderiv
    have h00 := (h0 i).1
    simp only [gNew, h00, hd]
    by_cases hi : i = 0
    · simp only [hi, if_true, A, b, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, div_one, mul_zero]
      field_simp
      ring
    · have hi1 : i = 1 := by revert hi; fin_cases i <;> simp
      subst hi1
      simp only [hi, if_false, A, b, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, div_one, mul_zero]
      field_simp
      ring
  · intro i
    obtain ⟨hb0, hb1, hb2⟩ := section5_c2_bounds (h i) (hM i) (hnorm i)
    have lip := section5_c2_lipschitz (h i) hb1 hb2
    have hHh := section5_holderWith_of_lipschitz (θ := θ) hR hθ (F := (h i).val) (hM i)
      (fun x hx y hy => (lip x hx y hy).1)
    have hHψ := section5_holderWith_of_lipschitz (θ := θ) hR hθ
      (F := fun t => 1 / √(1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) (hM i)
      (fun x hx y hy => by
        have := section5_psi_lipschitz ‖fderiv ℝ (h i).val x‖ ‖fderiv ℝ (h i).val y‖
        rw [Real.norm_eq_abs]
        refine this.trans ?_
        exact (abs_norm_sub_norm_le _ _).trans (lip x hx y hy).2)
    have hψ1 : ∀ t, |1 / √(1 + ‖fderiv ℝ (h i).val t‖ ^ 2)| ≤ 1 := by
      intro t
      have : 1 ≤ √(1 + ‖fderiv ℝ (h i).val t‖ ^ 2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg ‖fderiv ℝ (h i).val t‖]
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ this (by linarith)
    have hMi : M i ≤ M 0 + M 1 := by
      fin_cases i
      · simp; exact hM 1
      · simp; exact hM 0
    have hfun : gNew i = fun t => g i t - A - b * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        γ * (if i = 0 then b else -b) * (1 / √(1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) := by
      funext t
      simp only [gNew]
      ring
    rw [hfun]
    exact section5_vertical_face_bound (R := R) (θ := θ) hθ hγ₀ hγ hε hK (hM i) hMi hL0
      (by split_ifs <;> simp [abs_of_pos hε, abs_div, abs_neg]) (by split_ifs <;> simp) hb hA
      (g i) (h i).val _ (hgb i) (hgH i) hb0 hHh hψ1 hHψ hγpos

end PaperFormalization.Internal
