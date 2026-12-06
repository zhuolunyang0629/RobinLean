module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import PaperFormalization.Internal.Section5UHReducedWeights

/-! # Section 5 reduced data bounds (Lemma 5.5): Pointwise lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

theorem section5_rd_avg_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε B : ℝ} (hε : 0 < ε)
    (p : ℝ → V) (hp : ∀ᵐ z ∂(volume.restrict (Ioo (-ε) ε)), ‖p z‖ ≤ B) :
    ‖(2 * ε)⁻¹ • ∫ z in Ioo (-ε) ε, p z‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo (-ε) ε)) hp
  have hv : (volume.restrict (Ioo (-ε) ε)).real univ = 2 * ε := by
    simp [Measure.real]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hv] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 * ε)⁻¹ * ‖∫ z in Ioo (-ε) ε, p z‖ ≤ (2 * ε)⁻¹ * (B * (2 * ε)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = B := by field_simp

theorem section5_rd_essSup_le {ε B : ℝ} (d : ℝ → ℝ)
    (hdm : AEStronglyMeasurable d (volume.restrict (Ioo (-ε) ε)))
    (hd : ∀ᵐ z ∂(volume.restrict (Ioo (-ε) ε)), |d z| ≤ B) :
    eLpNorm d ∞ (volume.restrict (Ioo (-ε) ε)) ≤ ENNReal.ofReal B := by
  rw [eLpNorm_exponent_top hdm]
  exact eLpNormEssSup_le_of_ae_bound (by simpa [Real.norm_eq_abs] using hd)

theorem section5_rd_real_of_ofReal_F {x C a b e f : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C *
      (ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal e * ENNReal.ofReal f)) :
    x ≤ C * (a * b + e * f) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_mul hC] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem section5_rd_real_of_ofReal_G {x C ε Bd q : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hBd : 0 ≤ Bd)
    (hq : 0 ≤ q) (d : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ)
    (hd : MeasureTheory.eLpNorm d ∞ μ ≤ ENNReal.ofReal Bd)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * MeasureTheory.eLpNorm d ∞ μ + ENNReal.ofReal q)) :
    x ≤ C * (ε * Bd + q) := by
  have h2 : ENNReal.ofReal x ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * ENNReal.ofReal Bd + ENNReal.ofReal q) :=
    h.trans (by gcongr)
  rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add (by positivity) hq,
    ← ENNReal.ofReal_mul hC] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem section5_rd_F_bound {x CS ε r δ e K Λ A Cδ s avgd nDb : ℝ} (σ : ℝ)
    (hCS : 0 ≤ CS) (hε : 0 < ε) (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (hA : 0 ≤ A) (hCδ : 0 ≤ Cδ) (hδ : 0 ≤ δ) (hδs : δ ≤ Cδ * s ^ 2)
    (havg : 0 ≤ avgd) (havg' : avgd ≤ δ / (2 * ε) * (K / s)) (hDb0 : 0 ≤ nDb) (hDb : nDb ≤ Λ * (K / s))
    (he : |e| ≤ A * r ^ (2 + σ))
    (h : x ≤ CS * (ε * r * avgd + |e| * nDb)) :
    x ≤ (CS * Cδ * K / 2) * r ^ (1 : ℝ) * s ^ (1 : ℝ) +
      (CS * A * Λ * K) * r ^ (2 + σ) * s ^ (-1 : ℝ) := by
  have h1 : ε * r * avgd ≤ (Cδ * K / 2) * r * s := by
    calc ε * r * avgd ≤ ε * r * (δ / (2 * ε) * (K / s)) := by gcongr
      _ = r * δ * K / (2 * s) := by field_simp
      _ ≤ r * (Cδ * s ^ 2) * K / (2 * s) := by gcongr
      _ = (Cδ * K / 2) * r * s := by field_simp
  have h2 : |e| * nDb ≤ A * r ^ (2 + σ) * (Λ * (K / s)) := by
    gcongr
  have h3 : x ≤ CS * ((Cδ * K / 2) * r * s + A * r ^ (2 + σ) * (Λ * (K / s))) :=
    h.trans (by gcongr)
  rw [Real.rpow_one, Real.rpow_one, Real.rpow_neg hs.le, Real.rpow_one]
  calc x ≤ _ := h3
    _ = _ := by field_simp

theorem section5_rd_G2_bound (γ₀ γ M0 M1 K rθ s0 s1 g0 g1 : ℝ) (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs0le : s0 ≤ 1 + M0) (hs1le : s1 ≤ 1 + M1)
    (hg0 : |g0| ≤ K * rθ) (hg1 : |g1| ≤ K * rθ) (hK : 0 ≤ K) (hrθ : 0 ≤ rθ) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) :
    |-γ⁻¹ * s0 * g0 - γ⁻¹ * s1 * g1| ≤ γ₀⁻¹ * ((1 + M0) + (1 + M1)) * K * rθ := by
  have hγ : 0 < γ := lt_of_lt_of_le hγ₀ hle
  have hinv : γ⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hle
  have hKr : 0 ≤ K * rθ := mul_nonneg hK hrθ
  have t0 : |γ⁻¹ * s0 * g0| ≤ γ₀⁻¹ * (1 + M0) * (K * rθ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hγ.le), abs_of_nonneg hs0]
    gcongr
  have t1 : |γ⁻¹ * s1 * g1| ≤ γ₀⁻¹ * (1 + M1) * (K * rθ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hγ.le), abs_of_nonneg hs1]
    gcongr
  have e : -γ⁻¹ * s0 * g0 - γ⁻¹ * s1 * g1 = -(γ⁻¹ * s0 * g0) - γ⁻¹ * s1 * g1 := by ring
  rw [e]
  calc |-(γ⁻¹ * s0 * g0) - γ⁻¹ * s1 * g1| ≤ |-(γ⁻¹ * s0 * g0)| + |γ⁻¹ * s1 * g1| := abs_sub _ _
    _ ≤ γ₀⁻¹ * (1 + M0) * (K * rθ) + γ₀⁻¹ * (1 + M1) * (K * rθ) := by rw [abs_neg]; linarith
    _ = _ := by ring

theorem section5_rd_pointwise_final {d : ℕ}
    (ε μ R σ σ' θ K CS CS0 Aq Cδ Λ c5 : ℝ) (t : EuclideanSpace ℝ (Fin d))
    (dd vv : ℝ → ℝ) (pp : ℝ → EuclideanSpace ℝ (Fin d))
    (F0 Db : EuclideanSpace ℝ (Fin d)) (G1 G2 e δ b : ℝ)
    (hμ : 0 < μ) (hε : 0 < ε) (ht0 : 0 < ‖t‖) (htR : ‖t‖ < R) (hK : 0 ≤ K)
    (hCS : 0 ≤ CS) (hCSle : CS ≤ CS0) (hAq : 0 ≤ Aq) (hCδ : 0 ≤ Cδ) (hΛ : 0 ≤ Λ) (hc5 : 0 ≤ c5)
    (hσ'0 : 0 ≤ σ') (hσ'1 : σ' < 1) (hσ'σ : σ' ≤ σ) (hσ'θ : σ' ≤ θ)
    (hδ0 : 0 ≤ δ) (hδρ : δ ≤ Cδ * ((ε + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2)
    (he : |e| ≤ Aq * ‖t‖ ^ (2 + σ))
    (hdm : MeasureTheory.AEStronglyMeasurable dd (volume.restrict (Set.Ioo (-ε) ε)))
    (hd : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
      |dd z| ≤ (δ / (2 * ε)) * (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))))
    (hp : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
      ‖pp z‖ ≤ Λ * (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))))
    (hv : ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), |vv z| ≤ K)
    (hb : b = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, vv z)
    (hDb : Db = (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, pp z)
    (hFb : ENNReal.ofReal ‖F0‖ ≤ ENNReal.ofReal CS *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) +
        ENNReal.ofReal |e| * ENNReal.ofReal ‖Db‖))
    (hGb : ENNReal.ofReal |G1| ≤ ENNReal.ofReal CS *
      (ENNReal.ofReal ε * MeasureTheory.eLpNorm dd ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
        ENNReal.ofReal (‖t‖ ^ 2 * |b|)))
    (hG2 : |G2| ≤ c5 * K * ‖t‖ ^ θ) :
    ‖μ⁻¹ • F0‖ / (‖t‖ ^ σ' * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
      K * (Real.sqrt (max μ 1) / μ) *
        ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - σ') + (CS0 * Aq * Λ) * R ^ (2 + σ + -1 - 1 - σ')) ∧
    ‖μ⁻¹ * (G1 + G2)‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
      K * (Real.sqrt (max μ 1) / μ) *
        ((CS0 * Cδ / 2) * R ^ (0 + 1 - 1 - (σ' - 1)) + CS0 * R ^ (2 + 0 - 1 - (σ' - 1)) +
          c5 * R ^ (θ + 0 - 1 - (σ' - 1))) := by
  set r := ‖t‖ with hr
  set s := (ε + r ^ 2) ^ (1 / 2 : ℝ) with hs
  have hρ : 0 < ε + r ^ 2 := by positivity
  have hs0 : 0 < s := Real.rpow_pos_of_pos hρ _
  have hsneg : (ε + r ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hρ.le]
  rw [hsneg] at hd hp
  have hKs : K * s⁻¹ = K / s := by rw [div_eq_mul_inv]
  rw [hKs] at hd hp
  have hr0 : 0 ≤ r := norm_nonneg t
  -- averages
  have havg_d : (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z| ≤ δ / (2 * ε) * (K / s) := by
    have := section5_rd_avg_le (V := ℝ) hε (fun z => |dd z|) (by
      filter_upwards [hd] with z hz
      rwa [Real.norm_eq_abs, abs_abs])
    exact (le_abs_self _).trans (by simpa [smul_eq_mul, Real.norm_eq_abs] using this)
  have havg_d0 : 0 ≤ (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z| :=
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun z => abs_nonneg _)
  have hDb_le : ‖Db‖ ≤ Λ * (K / s) := by
    rw [hDb]; exact section5_rd_avg_le hε pp hp
  have hb_le : |b| ≤ K := by
    have := section5_rd_avg_le (V := ℝ) hε vv hv
    rw [hb]; simpa [smul_eq_mul, Real.norm_eq_abs] using this
  have hess := section5_rd_essSup_le dd hdm hd
  -- F bound
  have hF1 := section5_rd_real_of_ofReal_F hCS (by positivity) havg_d0 (abs_nonneg e)
    (norm_nonneg Db) hFb
  have hF2 : ‖F0‖ ≤ CS0 * (ε * r * ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd z|) + |e| * ‖Db‖) :=
    hF1.trans (mul_le_mul_of_nonneg_right hCSle (by positivity))
  have hF3 := section5_rd_F_bound σ (hCS.trans hCSle) hε hr0 hs0 hK hΛ hAq hCδ hδ0 hδρ havg_d0
    havg_d (norm_nonneg Db) hDb_le he hF2
  -- G1 bound
  have hG1a := section5_rd_real_of_ofReal_G hCS hε.le (by positivity) (by positivity) dd _ hess hGb
  have hG1b : |G1| ≤ CS0 * (ε * (δ / (2 * ε) * (K / s)) + r ^ 2 * K) := by
    refine hG1a.trans (mul_le_mul hCSle ?_ (by positivity) (hCS.trans hCSle))
    have : r ^ 2 * |b| ≤ r ^ 2 * K := mul_le_mul_of_nonneg_left hb_le (by positivity)
    rw [mul_comm (‖t‖ ^ 2)]
    linarith [this, show ‖t‖ ^ 2 * |b| = r ^ 2 * |b| from rfl]
  have hG1c : ε * (δ / (2 * ε) * (K / s)) ≤ Cδ * K / 2 * s := by
    calc ε * (δ / (2 * ε) * (K / s)) = δ * K / (2 * s) := by field_simp
      _ ≤ Cδ * s ^ 2 * K / (2 * s) := by gcongr
      _ = Cδ * K / 2 * s := by field_simp
  have hs1 : s ^ (1 : ℝ) = s := Real.rpow_one s
  have hs0' : s ^ (0 : ℝ) = 1 := Real.rpow_zero s
  have hr2 : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_two r
  have hr0' : r ^ (0 : ℝ) = 1 := Real.rpow_zero r
  have hr1 : r ^ (1 : ℝ) = r := Real.rpow_one r
  have hsm1 : s ^ (-1 : ℝ) = s⁻¹ := by rw [Real.rpow_neg hs0.le, Real.rpow_one]
  have key := section5_rd_weighted_pointwise μ ε R r σ σ' θ K (CS0 * Cδ / 2) (CS0 * Aq * Λ)
    (CS0 * Cδ / 2) CS0 c5 ‖F0‖ |G1| |G2| hμ hε ht0 htR hK
    (by have := hCS.trans hCSle; positivity) (by have := hCS.trans hCSle; positivity)
    (by have := hCS.trans hCSle; positivity) (hCS.trans hCSle) hc5 hσ'0 hσ'1 hσ'σ hσ'θ
    (norm_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (hF3.trans (le_of_eq (by ring)))
    (by rw [hr0', hs1, hr2, hs0']; refine hG1b.trans ?_; nlinarith [mul_le_mul_of_nonneg_left hG1c (hCS.trans hCSle)])
    (by rw [hs0']; linarith [hG2])
  refine ⟨?_, ?_⟩
  · have e1 : ‖μ⁻¹ • F0‖ = ‖F0‖ / μ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ), inv_mul_eq_div]
    rw [e1]; exact key.1
  · have e2 : ‖μ⁻¹ * (G1 + G2)‖ ≤ (|G1| + |G2|) / μ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hμ.le
    exact (div_le_div_of_nonneg_right e2 (by positivity)).trans key.2

theorem section5_rd_sqrt_le_one_add (x m : ℝ) (hx : 0 ≤ x) (hxm : x ≤ m) :
    Real.sqrt (1 + x ^ 2) ≤ 1 + m := by
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul hxm hxm hx (hx.trans hxm)]

theorem section5_rd_delta_bound (ε μ r e Aq Rσ Cδ δ : ℝ) (hε : 0 < ε) (hμ : 0 < μ)
    (hAq : 0 < Aq) (hRσ : 0 ≤ Rσ) (hδ : δ = ε + μ * r ^ 2 + e) (he : e ≤ Aq * (r ^ 2 * Rσ))
    (hCδ : Cδ = 1 + μ + Aq * Rσ) : δ ≤ Cδ * (ε + r ^ 2) := by
  rw [hδ, hCδ]
  nlinarith [sq_nonneg r, mul_nonneg hμ.le hε.le, mul_nonneg (mul_nonneg hAq.le hRσ) hε.le]

theorem section5_rd_mul_le (K C D : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    K * C ≤ (C + D + 1) * K := by
  nlinarith [mul_nonneg hK hD]

theorem section5_rd_mul_le' (K C D : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    K * D ≤ (C + D + 1) * K := by
  nlinarith [mul_nonneg hK hC]

end PaperFormalization.Internal
