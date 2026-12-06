module

public import PaperFormalization.Internal.Section8SetupForcingArith
public import PaperFormalization.Internal.Section8SetupAffAux
public import PaperFormalization.Internal.Section8SetupCoeff
public import PaperFormalization.Internal.Section5AffineForcing

/-! # Section 8 thin-regime setup: the datum forcing after the Γ-weighted subtraction

`section8_affine_forcing_bounds : A52.s8_affine_forcing_bounds_statement` (pattern
`section5_affine_forcing_bounds`). At `t` in the ball, `G₂ = −(Σ Γᵢ(t)⁻¹ sᵢ Xᵢ + ⟨b′, ∇h₀ − ∇h₁⟩)` with
`Xᵢ = gᵢ − A − ⟨b′,t⟩ − bₙ(±ε/2 + hᵢ)` (the Robin shift cancels, `section8_af_G2_identity`). Off resonance the
linear part is `⟨Σ Γᵢ(0)⁻¹∇gᵢ(0) − bₙ(Γ₀(0)⁻¹∇Γ₀(0) − Γ₁(0)⁻¹∇Γ₁(0)) + (2μ − 2γ̄⁻¹)b′, t⟩ = 0` (coefficient cancellation) and the
rest is `section8_af_noncrit_bound`; at resonance `b′ = 0` and the bound is `section8_af_crit_bound`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4 PaperFormalization.Section5
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_affine_forcing_bounds : s8_affine_forcing_bounds_statement := by
  intro d R μ γ₀ Λ γbar k₀ K hR hμ σ β hσ hσ1 hγ₀ hβ hβσ hk₀ hK M hM
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform d R μ hR hμ σ hσ hσ1 M hM
  have hg1 : 0 ≤ γ₀⁻¹ := inv_nonneg.2 hγ₀.le
  have hΛa : 0 ≤ |Λ| := abs_nonneg _
  have hKd : 0 ≤ K / k₀ := div_nonneg hK hk₀.le
  have hM0 := hM 0
  have hM1 := hM 1
  have hRb : 0 ≤ R ^ (β : ℝ) := Real.rpow_nonneg hR.le _
  obtain ⟨cT, hcT_def⟩ : ∃ x : ℝ, x = (if μ * γbar = 1 then 0 else |2 * μ - 2 * γbar⁻¹|⁻¹) := ⟨_, rfl⟩
  have hcT : 0 ≤ cT := by
    rw [hcT_def]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (abs_nonneg _)
  obtain ⟨Bn, hBn_def⟩ : ∃ x : ℝ, x = K * γ₀⁻¹ := ⟨_, rfl⟩
  obtain ⟨Bb, hBb_def⟩ : ∃ x : ℝ, x = cT * (2 * γ₀⁻¹ * (K / k₀) + K * γ₀⁻¹ * (2 * γ₀⁻¹ * |Λ|)) := ⟨_, rfl⟩
  have hBn : 0 ≤ Bn := by rw [hBn_def]; positivity
  have hBb : 0 ≤ Bb := by rw [hBb_def]; positivity
  obtain ⟨BX, hBX_def⟩ : ∃ x : ℝ, x = K / k₀ * (1 + R ^ (β : ℝ)) * R + |Λ| * Bn + Bb * R +
      Bn * ((M 0 + M 1) * R ^ 2) := ⟨_, rfl⟩
  have hBX : 0 ≤ BX := by rw [hBX_def]; positivity
  obtain ⟨S, hS_def⟩ : ∃ x : ℝ, x = 1 + (M 0 + M 1) ^ 2 / 2 * R ^ 2 := ⟨_, rfl⟩
  have hS : 0 ≤ S := by rw [hS_def]; positivity
  obtain ⟨Cn, hCn_def⟩ : ∃ x : ℝ, x = 2 * γ₀⁻¹ * (K / k₀) +
      (2 * (γ₀⁻¹ * γ₀⁻¹ * |Λ| * (K / k₀ * (1 + R ^ (β : ℝ)) + Bb)) +
        2 * (Bn * (γ₀⁻¹ * γ₀⁻¹ * |Λ| * |Λ| + γ₀⁻¹ * |Λ|)) + Bn * γ₀⁻¹ * (M 0 + M 1) +
        γ₀⁻¹ * (M 0 ^ 2 + M 1 ^ 2) / 2 * BX) * R ^ (1 - (β : ℝ)) + Bb * Aq * R ^ ((σ : ℝ) - β) :=
    ⟨_, rfl⟩
  obtain ⟨Cc, hCc_def⟩ : ∃ x : ℝ, x = γ₀⁻¹ * S * K * (1 + R ^ (β : ℝ)) +
      2 * (γ₀⁻¹ * ((M 0 + M 1) ^ 2 / 2 * R * |Λ| + |Λ|)) + 2 * (γ₀⁻¹ * S * ((M 0 + M 1) * R)) := ⟨_, rfl⟩
  have hr1 : 0 ≤ R ^ (1 - (β : ℝ)) := Real.rpow_nonneg hR.le _
  have hr2 : 0 ≤ R ^ ((σ : ℝ) - β) := Real.rpow_nonneg hR.le _
  have hCn : 0 ≤ Cn := by rw [hCn_def]; positivity
  have hCc : 0 ≤ Cc := by rw [hCc_def]; positivity
  refine ⟨1 + Cn + Cc, by linarith, ?_⟩
  intro ε hε h Γ g k hk hΓ hγbar hh hnorm hgap hgc hg0 hgn c gNew s t ht
  have hball0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    Metric.mem_ball_self hR
  have hnt : ‖t‖ < R := mem_ball_zero_iff.1 ht
  have hnt0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hkpos : ∀ i, 0 < k i := fun i => hk₀.trans_le (hk i)
  have hKk : ∀ i, K / k i ≤ K / k₀ := fun i => div_le_div_of_nonneg_left hK hk₀ (hk i)
  have jet := fun i => section5_af_g_jet β (g i) hR hK (hkpos i) (hgc i) (hgn i)
  -- Γ facts
  have hΓ0 : ∀ i, γ₀ ≤ Γ i 0 := fun i => ((hΓ i).1 0 hball0).1
  have hΓt : ∀ i, γ₀ ≤ Γ i t := fun i => ((hΓ i).1 t ht).1
  have hΓpos : ∀ i, 0 < Γ i t := fun i => hγ₀.trans_le (hΓt i)
  have hΛΛ : Λ ≤ |Λ| := le_abs_self Λ
  have gj := fun i => section8_af_gamma_jet hR (Γ i) (hΓ i).2.1 (hΓ i).2.2.1 (hΓ i).2.2.2 t ht
  have hgr : ∀ i, ‖gradient (g i) 0‖ ≤ K / k₀ := by
    intro i
    have e : gradient (g i) 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (g i) 0) := rfl
    rw [e, LinearIsometryEquiv.norm_map]
    exact (jet i).1.trans (hKk i)
  have hΓr : ∀ i, ‖gradient (Γ i) 0‖ ≤ |Λ| := by
    intro i
    have e : gradient (Γ i) 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (Γ i) 0) := rfl
    rw [e, LinearIsometryEquiv.norm_map]
    exact ((hΓ i).2.2.1 0 hball0).trans hΛΛ
  have hcb := section8_aff_coeff_bounds ε μ γbar γ₀ Λ (K / k₀) K Γ g hε hγ₀ hΓ0 hg0 hgr hΓr
  rw [← hcT_def] at hcb
  have hbn : |c.2.2| ≤ Bn := by rw [hBn_def]; exact hcb.2.1
  have hbT : ‖c.2.1‖ ≤ Bb := by rw [hBb_def]; exact hcb.2.2
  -- coefficient cancellation
  have hγbar0 : 0 < γbar := by
    rw [hγbar]
    exact div_pos two_pos (add_pos (inv_pos.2 (hγ₀.trans_le (hΓ0 0))) (inv_pos.2 (hγ₀.trans_le (hΓ0 1))))
  have hV1 := section8_affine_coefficients d ε μ γbar Γ g (fun i => (h i).val) hε hγbar0
    (hγ₀.trans_le (hΓ0 0)) (hγ₀.trans_le (hΓ0 1)) hh
  have n1 := (section8_affine_datum_zero ε c.1 c.2.2 c.2.1 Γ g (fun i => (h i).val) 0 (hh 0).1
    (hh 0).2).symm.trans (hV1.1 0)
  have n2 := (section8_affine_datum_zero ε c.1 c.2.2 c.2.1 Γ g (fun i => (h i).val) 1 (hh 1).1
    (hh 1).2).symm.trans (hV1.1 1)
  rw [section5_af_ite_zero, section5_af_ite_zero] at n1
  rw [section5_af_ite_one, section5_af_ite_one] at n2
  -- graph facts at `t`
  have hv : ∀ i, |(h i).val t| ≤ M i * ‖t‖ ^ 2 := fun i =>
    section5_af_val_le σ (h i) (hM i) (hnorm i) (hh i).2 (hh i).1 ht
  have hgrh : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i * ‖t‖ := fun i =>
    section5_af_grad_le σ (h i) (hM i) (hnorm i) (hh i).2 ht
  have hs : ∀ i, 1 ≤ s i t ∧ |s i t - 1| ≤ M i ^ 2 / 2 * ‖t‖ ^ 2 := by
    intro i
    obtain ⟨s1, s2⟩ := section5_af_scale_bounds ‖fderiv ℝ (h i).val t‖
    have hsd : s i t = Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) := rfl
    rw [hsd]
    refine ⟨s1, ?_⟩
    rw [abs_of_nonneg (by linarith only [s1])]
    have := pow_le_pow_left₀ (norm_nonneg _) (hgrh i) 2
    rw [mul_pow] at this
    linarith only [s2, this]
  have hMi : ∀ i, M i ≤ M 0 + M 1 :=
    Fin.forall_fin_two.2 ⟨by linarith only [hM1], by linarith only [hM0]⟩
  -- the reduction of `G₂`
  obtain ⟨X0, hX0⟩ : ∃ x : ℝ, x = g 0 t - c.1 - inner ℝ c.2.1 t - c.2.2 * (ε / 2 + (h 0).val t) := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = g 1 t - c.1 - inner ℝ c.2.1 t - c.2.2 * (-ε / 2 + (h 1).val t) := ⟨_, rfl⟩
  have hX0e : X0 = (g 0 t - g 0 0) + Γ 0 0 * c.2.2 - inner ℝ c.2.1 t - c.2.2 * (h 0).val t := by
    rw [hX0]; linarith only [n1]
  have hX1e : X1 = (g 1 t - g 1 0) - Γ 1 0 * c.2.2 - inner ℝ c.2.1 t - c.2.2 * (h 1).val t := by
    rw [hX1]; linarith only [n2]
  have hG2 : -(Γ 0 t)⁻¹ * s 0 t * gNew 0 t - (Γ 1 t)⁻¹ * s 1 t * gNew 1 t =
      -((Γ 0 t)⁻¹ * s 0 t * X0 + (Γ 1 t)⁻¹ * s 1 t * X1 +
        (inner ℝ c.2.1 (gradient (h 0).val t) - inner ℝ c.2.1 (gradient (h 1).val t))) := by
    have := section8_af_G2_identity (Γ 0 t) (Γ 1 t) (s 0 t) (s 1 t) X0 X1
      (inner ℝ c.2.1 (gradient (h 0).val t)) (inner ℝ c.2.1 (gradient (h 1).val t)) c.2.2
      (hΓpos 0).ne' (hΓpos 1).ne' (lt_of_lt_of_le one_pos (hs 0).1).ne'
      (lt_of_lt_of_le one_pos (hs 1).1).ne'
    rw [← this, hX0, hX1]
    simp only [gNew, s, s8AffineDatum, section5_af_ite_one, ↓reduceIte]
  have hQ0 : (Γ 0 t)⁻¹ * Γ 0 t = 1 := inv_mul_cancel₀ (hΓpos 0).ne'
  have hQ1 : (Γ 1 t)⁻¹ * Γ 1 t = 1 := inv_mul_cancel₀ (hΓpos 1).ne'
  have hiQ : ∀ i, |(Γ i t)⁻¹| ≤ γ₀⁻¹ := fun i => by
    rw [abs_of_pos (inv_pos.2 (hΓpos i))]; exact inv_anti₀ hγ₀ (hΓt i)
  have hga : ∀ i, |g i t - g i 0| ≤ K / k₀ * (1 + R ^ (β : ℝ)) * ‖t‖ := fun i =>
    ((jet i).2.2 t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKk i)
      (by positivity)) hnt0)
  have hδ : ∀ i, |Γ i t - Γ i 0| ≤ |Λ| * ‖t‖ := fun i =>
    (gj i).1.trans (mul_le_mul_of_nonneg_right hΛΛ hnt0)
  have hP : ∀ i, |Γ i 0| ≤ |Λ| := fun i => by
    rw [abs_of_pos (hγ₀.trans_le (hΓ0 i))]; exact ((hΓ i).1 0 hball0).2.trans hΛΛ
  rw [hG2, abs_neg]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · -- off resonance
    have lin0 := congrArg (fun v => inner ℝ v t) (hV1.2.1 hne)
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, section5_af_inner_gradient,
      inner_zero_left] at lin0
    have hγi : 2 * γbar⁻¹ = (Γ 0 0)⁻¹ + (Γ 1 0)⁻¹ := by rw [hγbar, inv_div]; ring
    have hr_eq : inner ℝ c.2.1 (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t) =
        inner ℝ c.2.1 (gradient (h 0).val t) - inner ℝ c.2.1 (gradient (h 1).val t) -
          2 * μ * inner ℝ c.2.1 t := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right]
    have key : (Γ 0 t)⁻¹ * s 0 t * X0 + (Γ 1 t)⁻¹ * s 1 t * X1 +
        (inner ℝ c.2.1 (gradient (h 0).val t) - inner ℝ c.2.1 (gradient (h 1).val t)) =
      (Γ 0 0)⁻¹ * (g 0 t - g 0 0 - fderiv ℝ (g 0) 0 t) + (Γ 1 0)⁻¹ * (g 1 t - g 1 0 - fderiv ℝ (g 1) 0 t) +
        ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹) * ((g 0 t - g 0 0) - inner ℝ c.2.1 t) +
        ((Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * ((g 1 t - g 1 0) - inner ℝ c.2.1 t) -
        c.2.2 * (((Γ 0 t)⁻¹ * (Γ 0 t - Γ 0 0) -
            (Γ 0 0)⁻¹ * ((Γ 0 t - Γ 0 0) - (Γ 0 t - Γ 0 0 - fderiv ℝ (Γ 0) 0 t))) -
          ((Γ 1 t)⁻¹ * (Γ 1 t - Γ 1 0) -
            (Γ 1 0)⁻¹ * ((Γ 1 t - Γ 1 0) - (Γ 1 t - Γ 1 0 - fderiv ℝ (Γ 1) 0 t)))) -
        c.2.2 * ((Γ 0 t)⁻¹ * (h 0).val t + (Γ 1 t)⁻¹ * (h 1).val t) +
        inner ℝ c.2.1 (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t) +
        ((Γ 0 t)⁻¹ * (s 0 t - 1) * X0 + (Γ 1 t)⁻¹ * (s 1 t - 1) * X1) := by
      linear_combination lin0 + inner ℝ c.2.1 t * hγi + c.2.2 * hQ0 - c.2.2 * hQ1 +
        (Γ 0 t)⁻¹ * hX0e + (Γ 1 t)⁻¹ * hX1e - hr_eq
    rw [key]
    have hiP : ∀ i, |(Γ i 0)⁻¹| ≤ γ₀⁻¹ := fun i => by
      rw [abs_of_pos (inv_pos.2 (hγ₀.trans_le (hΓ0 i)))]; exact inv_anti₀ hγ₀ (hΓ0 i)
    have hd : ∀ i, |(Γ i t)⁻¹ - (Γ i 0)⁻¹| ≤ γ₀⁻¹ * γ₀⁻¹ * (|Λ| * ‖t‖) := fun i =>
      (section8_inv_sub_le hγ₀ (hΓ0 i) (hΓt i)).trans (mul_le_mul_of_nonneg_left (hδ i) (by positivity))
    have hT : ∀ i, |g i t - g i 0 - fderiv ℝ (g i) 0 t| ≤ K / k₀ * ‖t‖ ^ (1 + (β : ℝ)) := fun i =>
      ((jet i).2.1 t ht).trans (mul_le_mul_of_nonneg_right (hKk i) (Real.rpow_nonneg hnt0 _))
    have hbt : |inner ℝ c.2.1 t| ≤ Bb * ‖t‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbT hnt0)
    have hE : ∀ i, |Γ i t - Γ i 0 - fderiv ℝ (Γ i) 0 t| ≤ |Λ| * ‖t‖ ^ 2 := fun i =>
      (gj i).2.trans (mul_le_mul_of_nonneg_right hΛΛ (by positivity))
    have hr : |inner ℝ c.2.1 (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t)| ≤
        Bb * (Aq * ‖t‖ ^ (1 + (σ : ℝ))) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hbT ((hAqp h hnorm hgap t ht).2) (norm_nonneg _) hBb)
    have hXb : ∀ {X : ℝ} {i : Fin 2}, (X = (g i t - g i 0) + Γ i 0 * c.2.2 - inner ℝ c.2.1 t -
        c.2.2 * (h i).val t ∨ X = (g i t - g i 0) - Γ i 0 * c.2.2 - inner ℝ c.2.1 t - c.2.2 * (h i).val t) →
        |X| ≤ BX := by
      intro X i hXi
      have b1 : |g i t - g i 0| ≤ K / k₀ * (1 + R ^ (β : ℝ)) * R :=
        (hga i).trans (mul_le_mul_of_nonneg_left hnt.le (by positivity))
      have b2 : |Γ i 0 * c.2.2| ≤ |Λ| * Bn := section8_abs_mul_le (hP i) hbn
      have b3 : |inner ℝ c.2.1 t| ≤ Bb * R := hbt.trans (mul_le_mul_of_nonneg_left hnt.le hBb)
      have b4 : |c.2.2 * (h i).val t| ≤ Bn * ((M 0 + M 1) * R ^ 2) :=
        section8_abs_mul_le hbn ((hv i).trans (mul_le_mul (hMi i) (pow_le_pow_left₀ hnt0 hnt.le 2)
          (by positivity) (by linarith)))
      rw [hBX_def]
      have a1 := abs_le.1 b1
      have a2 := abs_le.1 b2
      have a3 := abs_le.1 b3
      have a4 := abs_le.1 b4
      rcases hXi with hXi | hXi <;> rw [hXi, abs_le] <;> constructor <;>
        linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    have hfin := section8_af_noncrit_bound hnt0 hnt.le (NNReal.coe_nonneg β) (by exact_mod_cast hβσ)
      (by exact_mod_cast hσ1.le) hg1 hΛa hKd hBn hBb hAq.le hM0 hM1 hBX hbn (hiP 0) (hiP 1) (hiQ 0)
      (hiQ 1) (hd 0) (hd 1) (hga 0) (hga 1) (hT 0) (hT 1) hbt (hδ 0) (hδ 1) (hE 0) (hE 1) (hv 0) (hv 1) hr
      (hs 0).2 (hs 1).2 (hXb (Or.inl hX0e)) (hXb (i := 1) (Or.inr hX1e))
    rw [← hCn_def] at hfin
    exact hfin.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnt0 _))
  · -- at resonance: `b′ = 0`
    have hb0 : c.2.1 = 0 := hV1.2.2 heq
    rw [hb0] at hX0e hX1e ⊢
    simp only [inner_zero_left, sub_zero, add_zero] at hX0e hX1e ⊢
    have key : (Γ 0 t)⁻¹ * s 0 t * X0 + (Γ 1 t)⁻¹ * s 1 t * X1 =
        (Γ 0 t)⁻¹ * s 0 t * (g 0 t - g 0 0) + (Γ 1 t)⁻¹ * s 1 t * (g 1 t - g 1 0) +
          c.2.2 * ((Γ 0 t)⁻¹ * ((s 0 t - 1) * Γ 0 0 - (Γ 0 t - Γ 0 0))) -
          c.2.2 * ((Γ 1 t)⁻¹ * ((s 1 t - 1) * Γ 1 0 - (Γ 1 t - Γ 1 0))) -
          c.2.2 * ((Γ 0 t)⁻¹ * s 0 t * (h 0).val t + (Γ 1 t)⁻¹ * s 1 t * (h 1).val t) := by
      linear_combination c.2.2 * hQ0 - c.2.2 * hQ1 + (Γ 0 t)⁻¹ * s 0 t * hX0e + (Γ 1 t)⁻¹ * s 1 t * hX1e
    rw [key]
    have hsS : ∀ i, |s i t| ≤ S := fun i => by
      rw [abs_of_nonneg (by linarith only [(hs i).1]), hS_def]
      have h1 := abs_le.1 (hs i).2
      have h2 : M i ^ 2 / 2 * ‖t‖ ^ 2 ≤ (M 0 + M 1) ^ 2 / 2 * R ^ 2 := by
        have := mul_le_mul (pow_le_pow_left₀ (hM i) (hMi i) 2) (pow_le_pow_left₀ hnt0 hnt.le 2)
          (by positivity) (by positivity)
        linarith only [this]
      linarith only [h1.2, h2]
    have hs' : ∀ i, |s i t - 1| ≤ (M 0 + M 1) ^ 2 / 2 * R * ‖t‖ := fun i => by
      refine (hs i).2.trans ?_
      have := mul_le_mul (pow_le_pow_left₀ (hM i) (hMi i) 2) (mul_le_mul_of_nonneg_right hnt.le hnt0)
        (by positivity) (by positivity)
      have e : ‖t‖ ^ 2 = ‖t‖ * ‖t‖ := by ring
      rw [e]; linarith only [this]
    have hga' : ∀ i, |g i t - g i 0| ≤ K / k i * (1 + R ^ (β : ℝ)) * ‖t‖ := fun i => (jet i).2.2 t ht
    have hh' : ∀ i, |(h i).val t| ≤ (M 0 + M 1) * R * ‖t‖ := fun i => by
      refine (hv i).trans ?_
      have := mul_le_mul (hMi i) (mul_le_mul_of_nonneg_right hnt.le hnt0) (by positivity)
        (add_nonneg hM0 hM1)
      have e : ‖t‖ ^ 2 = ‖t‖ * ‖t‖ := by ring
      rw [e]; linarith only [this]
    have hfin := section8_af_crit_bound (bn := c.2.2) hnt0 hg1 hΛa hK (hkpos 0) (hkpos 1)
      (add_nonneg hM0 hM1) hS hRb hR.le (hiQ 0) (hiQ 1) (hsS 0) (hsS 1) (hs' 0) (hs' 1) (hga' 0) (hga' 1)
      (hP 0) (hP 1) (hδ 0) (hδ 1) (hh' 0) (hh' 1)
    rw [← hCc_def] at hfin
    refine hfin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : Cc ≤ 1 + Cn + Cc) ?_) hnt0)
    have := hkpos 0
    have := hkpos 1
    positivity

end PaperFormalization.Internal

end
