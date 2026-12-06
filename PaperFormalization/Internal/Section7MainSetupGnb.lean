module

public import PaperFormalization.Internal.Section7MainSetupGnbHolder
public import PaperFormalization.Internal.Section7MainSetupGnbScale
public import PaperFormalization.Internal.Section5MainAffMain

/-! # Theorem 1.2, setup core: the Hölder bound of the normalized datum

`C^{0,1/2}` bound of `gNew`: the affine-coefficient statement applied to the normalized datum `g / max 1 L`, then homogeneity. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_setupA_gnew : t7_setupA_gnew_statement := by
  intro d γ hγ σ M hM
  obtain ⟨CA, hCA, hAff⟩ := section5_affine_datum_lipschitz d (1 / 2) 1 γ σ (1 / 2) M one_pos hγ
    (by norm_num) (by rw [show (1 / 2 : ℝ≥0) = 2⁻¹ by norm_num]; exact inv_le_one_of_one_le₀ (by norm_num)) hM
  refine ⟨2 * CA, by positivity, ?_⟩
  intro ε L hε hL h g hg hh0 hnorm hg0 hgL i
  set c : ℝ := max 1 L with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcL : L ≤ c := le_max_right _ _
  have hcpos : 0 < c := by linarith
  have hcinv : 0 ≤ c⁻¹ := (inv_pos.mpr hcpos).le
  have hball0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    Metric.mem_ball_self (by norm_num)
  have hb : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), |c⁻¹ * g i t| ≤ 1 := by
    intro i t ht
    have h1 := hgL i t ht 0 hball0
    rw [hg0 i, sub_zero, sub_zero] at h1
    have h2 : ‖t‖ ≤ 1 / 2 := by
      have := mem_ball_zero_iff.mp ht; linarith
    rw [abs_mul, abs_of_nonneg hcinv, inv_mul_le_iff₀ hcpos, mul_one]
    nlinarith [norm_nonneg t]
  have hl : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      |c⁻¹ * g i t - c⁻¹ * g i t'| ≤ 1 * ‖t - t'‖ := by
    intro i t ht t' ht'
    rw [← mul_sub, abs_mul, abs_of_nonneg hcinv, inv_mul_le_iff₀ hcpos]
    have := hgL i t ht t' ht'
    nlinarith [norm_nonneg (t - t')]
  have key := (hAff ε 1 hε zero_le_one h (fun j s => c⁻¹ * g j s)
    (fun j => section7_gnb_scale_diff c (g j) (hg j)) hh0 hnorm hb hl).2.2.2.2.2 i
  have hsc : t7aGNew ε 1 γ hε one_pos hγ g hg (fun j => (h j).val) i =
      fun t => c * t7aGNew ε 1 γ hε one_pos hγ (fun j s => c⁻¹ * g j s)
        (fun j => section7_gnb_scale_diff c (g j) (hg j)) (fun j => (h j).val) i t :=
    funext fun t => section7_gnb_gnew_scale ε γ hε hγ g hg (fun j => (h j).val) c hcpos.ne' i t
  rw [hsc, section7_gnb_holder_norm_mul _ _ _ c hcpos.le]
  calc ENNReal.ofReal c * _ ≤ ENNReal.ofReal c * ENNReal.ofReal (CA * (1 + 1)) :=
        mul_le_mul' le_rfl key
    _ = ENNReal.ofReal (c * (CA * (1 + 1))) := (ENNReal.ofReal_mul hcpos.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hCA, hc1, hcL, max_le_iff.mpr ⟨(by linarith : (1:ℝ) ≤ L + 1), (by linarith : L ≤ L + 1)⟩])

end PaperFormalization.Internal

end
