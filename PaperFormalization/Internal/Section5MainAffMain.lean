module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Internal.Section5MainStatements4
public import PaperFormalization.Internal.Section5MainAffReal
public import PaperFormalization.Internal.Section5MainAffMVT
public import PaperFormalization.Internal.Section5MainAffLip
public import PaperFormalization.Internal.Section5MainAffConst
public import PaperFormalization.Internal.Section5MainAffHolder

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Each of the four summands of the `C²,σ` norm is bounded by the total. -/
theorem section5_aff_norm_parts {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) (M : ℝ) (hM : 0 ≤ M)
    (hn : section4C2HolderNorm σ h = ENNReal.ofReal M) :
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ h.val t‖ ≤ M) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (fderiv ℝ h.val) t‖ ≤ M) := by
  unfold section4C2HolderNorm at hn
  set a := section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) h.val
  set b := section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ h.val) with hb
  set c := section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ (fderiv ℝ h.val)) with hc
  set e := section3HolderSeminorm σ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (fderiv ℝ (fderiv ℝ h.val))
  have hb' : b ≤ ENNReal.ofReal M := by
    rw [← hn]
    calc b ≤ a + b := le_add_self
      _ ≤ a + b + c := le_self_add
      _ ≤ a + b + c + e := le_self_add
  have hc' : c ≤ ENNReal.ofReal M := by
    rw [← hn]
    calc c ≤ a + b + c := le_add_self
      _ ≤ a + b + c + e := le_self_add
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have : ENNReal.ofReal ‖fderiv ℝ h.val t‖ ≤ b := le_iSup (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R =>
      ENNReal.ofReal ‖fderiv ℝ h.val x‖) ⟨t, ht⟩
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (this.trans hb')
  · have : ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ h.val) t‖ ≤ c := le_iSup (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R =>
      ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ h.val) x‖) ⟨t, ht⟩
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (this.trans hc')

/-- AFF. The Lemma 5.6 affine coefficients and normalized datum. -/
theorem section5_affine_datum_lipschitz : affine_datum_lipschitz_statement := by
  intro d R₀ μ γ σ θ M hμ hγ hR₀ hθ hM
  classical
  let cT : ℝ := if μ * γ = 1 then 0 else 1 / |μ * γ - 1|
  have hcT : 0 ≤ cT := by
    simp only [cT]; split_ifs <;> positivity
  let Mx : ℝ := M 0 + M 1
  have hMx : 0 ≤ Mx := add_nonneg (hM 0) (hM 1)
  have hMi : ∀ i, M i ≤ Mx := by
    intro i; fin_cases i
    · exact le_add_of_nonneg_right (hM 1)
    · exact le_add_of_nonneg_left (hM 0)
  let K : ℝ := 1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ
  have hK1 : 1 ≤ K := by
    have : 0 ≤ cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ := by positivity
    simp only [K]; linarith only [this]
  have hcTK : cT ≤ K := by
    have : 0 ≤ 1 + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ := by positivity
    simp only [K]; linarith only [this]
  have hγK : 1 / γ ≤ K := by
    have : 0 ≤ 1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx := by positivity
    simp only [K]; linarith only [this]
  let T : ℝ := 1 + R₀ + (2 * R₀) ^ (1 - (θ : ℝ))
  have hTpow : 0 ≤ (2 * R₀) ^ (1 - (θ : ℝ)) := Real.rpow_nonneg (by linarith only [hR₀]) _
  have hT1 : 1 ≤ T := by simp only [T]; linarith only [hR₀, hTpow]
  have hKT : 1 ≤ K * T := by nlinarith only [hK1, hT1]
  refine ⟨K * T, by linarith only [hKT], ?_⟩
  intro ε L hε hL h g hg hh0 hnorm hgb hgL
  intro coeff A bTang bNormal gNew
  have hball0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    Metric.mem_ball_self hR₀
  have hAeq : A = (g 0 0 + g 1 0) / 2 := rfl
  have hbNeq : bNormal = (g 0 0 - g 1 0) / (2 * γ + ε) := rfl
  have hg0 : ∀ i, |g i 0| ≤ 1 := fun i => hgb i 0 hball0
  have hA : |A| ≤ 1 := by
    rw [hAeq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
    have := abs_add_le (g 0 0) (g 1 0)
    linarith only [this, hg0 0, hg0 1]
  have hbN : |bNormal| ≤ 1 / γ := by
    rw [hbNeq, abs_div, abs_of_pos (by linarith only [hγ, hε] : (0 : ℝ) < 2 * γ + ε),
      div_le_div_iff₀ (by linarith only [hγ, hε]) hγ]
    have := abs_sub (g 0 0) (g 1 0)
    nlinarith only [this, hg0 0, hg0 1, hγ, hε]
  have hgrad : ∀ i, ‖gradient (g i) 0‖ ≤ L := by
    intro i
    have hlip : LipschitzOnWith L.toNNReal (g i) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hL, dist_eq_norm]
      exact hgL i t ht t' ht'
    have h1 := norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hball0) hlip
    rw [Real.coe_toNNReal _ hL] at h1
    have e : gradient (g i) 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (g i) 0) := rfl
    rw [e, LinearIsometryEquiv.norm_map]
    exact h1
  have hbT : ‖bTang‖ ≤ cT * L := by
    by_cases hmg : μ * γ = 1
    · have : bTang = 0 := by simp [bTang, coeff, section5AffineCoefficients, hmg]
      rw [this, norm_zero]
      have : cT = 0 := by simp [cT, hmg]
      rw [this]; simp
    · have hne : μ * γ - 1 ≠ 0 := sub_ne_zero.mpr hmg
      have hb : bTang = (-1 / (2 * (μ * γ - 1))) • (gradient (g 0) 0 + gradient (g 1) 0) := by
        simp [bTang, coeff, section5AffineCoefficients, hmg]
      have hc : cT = 1 / |μ * γ - 1| := by simp [cT, hmg]
      rw [hb, norm_smul, hc]
      have hn1 : ‖gradient (g 0) 0 + gradient (g 1) 0‖ ≤ L + L :=
        (norm_add_le _ _).trans (add_le_add (hgrad 0) (hgrad 1))
      have hn2 : ‖(-1 / (2 * (μ * γ - 1)) : ℝ)‖ = 1 / (2 * |μ * γ - 1|) := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_mul, abs_two]
      rw [hn2]
      have hpos : 0 < |μ * γ - 1| := abs_pos.mpr hne
      calc 1 / (2 * |μ * γ - 1|) * ‖gradient (g 0) 0 + gradient (g 1) 0‖
          ≤ 1 / (2 * |μ * γ - 1|) * (L + L) :=
            mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = 1 / |μ * γ - 1| * L := by field_simp; ring
  have hfd : ∀ i, fderiv ℝ (h i).val 0 = 0 := fun i => (hh0 i).2.fderiv
  have hgr : ∀ i, gradient (h i).val 0 = 0 := by
    intro i
    have e : gradient (h i).val 0 = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (h i).val 0) := rfl
    rw [e, hfd i, map_zero]
  have hden : 2 * γ + ε ≠ 0 := by
    have : 0 < 2 * γ + ε := by linarith only [hγ, hε]
    exact this.ne'
  have hgN0 : ∀ i, gNew i 0 = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · show g 0 0 - A - inner ℝ bTang (0 : EuclideanSpace ℝ (Fin d)) -
        bNormal * ((if (0 : Fin 2) = 0 then ε / 2 else -ε / 2) + (h 0).val 0) -
        γ * ((if (0 : Fin 2) = 0 then -inner ℝ bTang (gradient (h 0).val 0) + bNormal
          else inner ℝ bTang (gradient (h 0).val 0) - bNormal) /
          Real.sqrt (1 + ‖fderiv ℝ (h 0).val 0‖ ^ 2)) = 0
      rw [(hh0 0).1, hgr 0, hfd 0]
      simp only [inner_zero_right, norm_zero, if_true, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.sqrt_one, div_one, neg_zero, zero_add, sub_zero]
      rw [hAeq, hbNeq]
      field_simp
      ring
    · show g 1 0 - A - inner ℝ bTang (0 : EuclideanSpace ℝ (Fin d)) -
        bNormal * ((if (1 : Fin 2) = 0 then ε / 2 else -ε / 2) + (h 1).val 0) -
        γ * ((if (1 : Fin 2) = 0 then -inner ℝ bTang (gradient (h 1).val 0) + bNormal
          else inner ℝ bTang (gradient (h 1).val 0) - bNormal) /
          Real.sqrt (1 + ‖fderiv ℝ (h 1).val 0‖ ^ 2)) = 0
      rw [(hh0 1).1, hgr 1, hfd 1]
      simp only [inner_zero_right, norm_zero, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, if_false,
        add_zero, ne_eq, not_false_eq_true, zero_pow, Real.sqrt_one, div_one, zero_sub, sub_zero,
        one_ne_zero]
      rw [hAeq, hbNeq]
      field_simp
      ring
  have hM12 : ∀ i, (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ‖fderiv ℝ (h i).val t‖ ≤ M i) ∧
      (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ‖fderiv ℝ (fderiv ℝ (h i).val) t‖ ≤ M i) :=
    fun i => section5_aff_norm_parts σ (h i) (M i) (hM i) (hnorm i)
  have hmvt := fun i => section5_aff_mvt R₀ (M i) (h i).val (h i).property (hM12 i).1 (hM12 i).2
  have hlip : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      |gNew i t - gNew i t'| ≤ (K * (L + 1)) * ‖t - t'‖ := by
    intro i t ht t' ht'
    let ν : EuclideanSpace ℝ (Fin d) → ℝ := fun s =>
      if i = 0 then -inner ℝ bTang (gradient (h i).val s) + bNormal
      else inner ℝ bTang (gradient (h i).val s) - bNormal
    have hν : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ∀ s' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |ν s - ν s'| ≤ (‖bTang‖ * M i) * ‖s - s'‖ := by
      intro s hs s' hs'
      have h1 : |fderiv ℝ (h i).val s bTang - fderiv ℝ (h i).val s' bTang| ≤
          (‖bTang‖ * M i) * ‖s - s'‖ := by
        rw [← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
        calc ‖(fderiv ℝ (h i).val s - fderiv ℝ (h i).val s') bTang‖
            ≤ ‖fderiv ℝ (h i).val s - fderiv ℝ (h i).val s'‖ * ‖bTang‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M i * ‖s - s'‖) * ‖bTang‖ :=
              mul_le_mul_of_nonneg_right ((hmvt i).2 s hs s' hs') (norm_nonneg _)
          _ = _ := by ring
      by_cases hi : i = 0
      · simp only [ν, if_pos hi, section5_aff_inner_gradient]
        rw [show -fderiv ℝ (h i).val s bTang + bNormal - (-fderiv ℝ (h i).val s' bTang + bNormal) =
          -(fderiv ℝ (h i).val s bTang - fderiv ℝ (h i).val s' bTang) by ring, abs_neg]
        exact h1
      · simp only [ν, if_neg hi, section5_aff_inner_gradient]
        rw [show fderiv ℝ (h i).val s bTang - bNormal - (fderiv ℝ (h i).val s' bTang - bNormal) =
          (fderiv ℝ (h i).val s bTang - fderiv ℝ (h i).val s' bTang) by ring]
        exact h1
    have hν' : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |ν s| ≤ ‖bTang‖ * M i + |bNormal| := by
      intro s hs
      have h1 : |fderiv ℝ (h i).val s bTang| ≤ ‖bTang‖ * M i := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (h i).val s bTang‖ ≤ ‖fderiv ℝ (h i).val s‖ * ‖bTang‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M i * ‖bTang‖ := mul_le_mul_of_nonneg_right ((hM12 i).1 s hs) (norm_nonneg _)
          _ = _ := by ring
      by_cases hi : i = 0
      · simp only [ν, if_pos hi, section5_aff_inner_gradient]
        calc |-fderiv ℝ (h i).val s bTang + bNormal| ≤ |-fderiv ℝ (h i).val s bTang| + |bNormal| :=
              abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; linarith only [h1]
      · simp only [ν, if_neg hi, section5_aff_inner_gradient]
        calc |fderiv ℝ (h i).val s bTang - bNormal| ≤ |fderiv ℝ (h i).val s bTang| + |bNormal| :=
              abs_sub _ _
          _ ≤ _ := by linarith only [h1]
    have hDh : ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ∀ s' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |‖fderiv ℝ (h i).val s‖ - ‖fderiv ℝ (h i).val s'‖| ≤ M i * ‖s - s'‖ :=
      fun s hs s' hs' => (abs_norm_sub_norm_le _ _).trans ((hmvt i).2 s hs s' hs')
    have key := section5_aff_gnew_lip (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) (g i) (h i).val ν
      (fun s => ‖fderiv ℝ (h i).val s‖) A bNormal (if i = 0 then ε / 2 else -ε / 2) γ L (M i)
      (‖bTang‖ * M i) (‖bTang‖ * M i + |bNormal|) bTang hγ.le (hM i)
      (by have := norm_nonneg bTang; have := hM i; positivity) (hgL i) (hmvt i).1 hDh hν hν'
      t ht t' ht'
    have hconst := section5_aff_const_le L cT γ (M i) Mx |bNormal| ‖bTang‖ hL hcT hγ (hM i) (hMi i)
      (norm_nonneg _) hbT (abs_nonneg _) hbN
    exact key.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))
  have hKT' : K ≤ K * T := by nlinarith only [hK1, hT1]
  refine ⟨hgN0, hA, ?_, ?_, ?_, ?_⟩
  · calc ‖bTang‖ ≤ cT * L := hbT
      _ ≤ K * T * L := mul_le_mul_of_nonneg_right (hcTK.trans hKT') hL
  · exact hbN.trans (hγK.trans hKT')
  · intro i t ht t' ht'
    refine (hlip i t ht t' ht').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right hKT' (by linarith only [hL])
  · intro i
    have h1 := section5_aff_holder_norm_le R₀ (K * (L + 1)) θ hR₀ (by positivity) hθ (gNew i)
      (hgN0 i) (hlip i)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : R₀ + (2 * R₀) ^ (1 - (θ : ℝ)) ≤ T := by simp only [T]; linarith only
    have hKL : 0 ≤ K * (L + 1) := by positivity
    calc K * (L + 1) * (R₀ + (2 * R₀) ^ (1 - (θ : ℝ))) ≤ K * (L + 1) * T :=
          mul_le_mul_of_nonneg_left hle hKL
      _ = K * T * (L + 1) := by ring

end PaperFormalization.Internal

end
