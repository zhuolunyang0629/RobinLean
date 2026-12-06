module

public import PaperFormalization.Internal.Section4FibreAbsoluteContinuity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Section 4 trace fibres: Stability

Continuous fibre representatives are unique, and their endpoint differences are bounded by
their function and derivative L1 differences. A subsequence argument transfers endpoint
identities under integrated approximation.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal

namespace PaperFormalization.Internal

theorem section4TraceFibre_interval_continuous_representative_unique {ε : ℝ} (hε : 0 < ε)
    {w q : ℝ → ℝ} (hw : ContinuousOn w (Icc (-ε) ε))
    (hq : ContinuousOn q (Icc (-ε) ε))
    (heq : w =ᵐ[volume.restrict (Ioo (-ε) ε)] q) :
    EqOn w q (Icc (-ε) ε) := by
  apply Measure.eqOn_Icc_of_ae_eq (μ := volume) (by linarith only [hε]) _ hw hq
  exact (ae_restrict_congr_set Ioo_ae_eq_Icc).mp heq

theorem section4TraceFibre_interval_representative_difference_bound {ε : ℝ} (hε : 0 < ε)
    {f g d e w q : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-ε) ε)) (hg : IntegrableOn g (Ioo (-ε) ε))
    (hd : IntegrableOn d (Ioo (-ε) ε)) (he : IntegrableOn e (Ioo (-ε) ε))
    (hwf : w =ᵐ[volume.restrict (Ioo (-ε) ε)] f)
    (hqg : q =ᵐ[volume.restrict (Ioo (-ε) ε)] g)
    (hw : ContinuousOn w (Icc (-ε) ε)) (hq : ContinuousOn q (Icc (-ε) ε))
    (hFTCw : ∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
      w z₂ - w z₁ = ∫ z in z₁..z₂, d z)
    (hFTCq : ∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
      q z₂ - q z₁ = ∫ z in z₁..z₂, e z) :
    ∀ z ∈ Icc (-ε) ε,
      |w z - q z| ≤ (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, |f s - g s|) +
        ∫ s in Ioo (-ε) ε, |d s - e s| := by
  have hdiff : ∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
      (w z₂ - q z₂) - (w z₁ - q z₁) = ∫ z in z₁..z₂, d z - e z := by
    intro z₁ hz₁ z₂ hz₂
    have hsub : uIcc z₁ z₂ ⊆ Icc (-ε) ε := uIcc_subset_Icc hz₁ hz₂
    have hdi : IntervalIntegrable d volume z₁ z₂ :=
      ((intervalIntegrable_iff' (μ := volume)).2
        ((integrableOn_Icc_iff_integrableOn_Ioo).2 hd |>.mono_set hsub))
    have hei : IntervalIntegrable e volume z₁ z₂ :=
      ((intervalIntegrable_iff' (μ := volume)).2
        ((integrableOn_Icc_iff_integrableOn_Ioo).2 he |>.mono_set hsub))
    rw [intervalIntegral.integral_sub hdi hei, ← hFTCw z₁ hz₁ z₂ hz₂,
      ← hFTCq z₁ hz₁ z₂ hz₂]
    ring
  intro z hz
  have hb := interval_representative_average_bound hε (hf.sub hg) (hd.sub he)
    (hwf.sub hqg) (hw.sub hq) hdiff z hz
  simp only [Pi.sub_apply] at hb
  have hmean : |(2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, f s - g s)| ≤
      (2 * ε)⁻¹ * (∫ s in Ioo (-ε) ε, |f s - g s|) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * ε))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioo (-ε) ε)) (fun s => f s - g s)
  have ht := abs_add_le (w z - q z - (2 * ε)⁻¹ * ∫ s in Ioo (-ε) ε, f s - g s)
    ((2 * ε)⁻¹ * ∫ s in Ioo (-ε) ε, f s - g s)
  have hcancel : (w z - q z - (2 * ε)⁻¹ * ∫ s in Ioo (-ε) ε, f s - g s) +
      (2 * ε)⁻¹ * ∫ s in Ioo (-ε) ε, f s - g s = w z - q z := sub_add_cancel _ _
  rw [hcancel] at ht
  exact ht.trans (by linarith only [hb, hmean])

theorem section4TraceFibre_tendsto_eLpNorm_sub_toReal_of_tendsto_Lp_two
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {U : ℕ → Lp F 2 μ} {u : Lp F 2 μ} (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun k => (eLpNorm (fun x => U k x - u x) 2 μ).toReal) atTop (𝓝 0) := by
  have heq (k : ℕ) : dist (U k) u =
      (eLpNorm (fun x => U k x - u x) 2 μ).toReal := by
    calc
      dist (U k) u = (eLpNorm ((U k : α → F) - (u : α → F)) 2 μ).toReal := Lp.dist_def _ _
      _ = _ := congrArg ENNReal.toReal (eLpNorm_congr_ae
        (Filter.Eventually.of_forall fun x => (show ((U k : α → F) - (u : α → F)) x = U k x - u x from rfl)))
  simpa only [heq] using tendsto_iff_dist_tendsto_zero.mp hU

theorem section4TraceFibre_tendsto_integral_norm_zero_of_tendsto_eLpNorm_two
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → F} (hf : ∀ k, MemLp (f k) 2 μ)
    (hlim : Tendsto (fun k => (eLpNorm (f k) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖f k x‖ ∂μ) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (measure_ne_top μ univ)
  have hb (k : ℕ) : (∫ x, ‖f k x‖ ∂μ) ≤ (eLpNorm (f k) 2 μ).toReal * C.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hf k).eLpNorm_ne_top hC)
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (hf k).aestronglyMeasurable)
    rw [eLpNorm_one_eq_lintegral_enorm (hf k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hf k).integrable (by norm_num)),
      ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg _)),
      ENNReal.toReal_mul] at h
    exact h
  exact squeeze_zero (fun k => integral_nonneg (fun x => norm_nonneg _)) hb
    (by simpa only [zero_mul] using hlim.mul_const C.toReal)

theorem section4TraceFibre_exists_subseq_ae_tendsto_zero_of_integral_tendsto_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} (hg : ∀ k, Integrable (g k) μ)
    (hpos : ∀ k x, 0 ≤ g k x)
    (hlim : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun k => g (ns k) x) atTop (𝓝 0) := by
  let G : ℕ → Lp ℝ 1 μ := fun k => (hg k).toL1 (g k)
  have hn (k : ℕ) : ‖G k‖ = ∫ x, g k x ∂μ := by
    rw [L1.norm_of_fun_eq_integral_norm]
    simp_rw [Real.norm_of_nonneg (hpos k _)]
  have hG : Tendsto G atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hn] using hlim
  exact (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae.elim fun ns hns => by
    refine ⟨ns, hns.1, ?_⟩
    have hrepr : ∀ᵐ x ∂μ, ∀ k, G (ns k) x = g (ns k) x :=
      ae_all_iff.mpr fun k => (hg (ns k)).coeFn_toL1
    filter_upwards [hns.2, hrepr, Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with x hx hr hz
    simpa only [hr, hz, Pi.zero_apply] using hx

theorem section4TraceFibre_ae_fibre_endpoints_of_integral_approximation
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ε : ℝ} (hε : 0 < ε)
    (f d : α × ℝ → ℝ) (F D : ℕ → α × ℝ → ℝ)
    (tr : Fin 2 → α → ℝ) (T : ℕ → Fin 2 → α → ℝ)
    (hF : ∀ k, Integrable (fun p => f p - F k p)
      (μ.prod (volume.restrict (Ioo (-ε) ε))))
    (hD : ∀ k, Integrable (fun p => d p - D k p)
      (μ.prod (volume.restrict (Ioo (-ε) ε))))
    (hT : ∀ k i, Integrable (fun t => T k i t - tr i t) μ)
    (hFlim : Tendsto (fun k => ∫ p, |f p - F k p|
      ∂μ.prod (volume.restrict (Ioo (-ε) ε))) atTop (𝓝 0))
    (hDlim : Tendsto (fun k => ∫ p, |d p - D k p|
      ∂μ.prod (volume.restrict (Ioo (-ε) ε))) atTop (𝓝 0))
    (hTlim : ∀ i, Tendsto (fun k => ∫ t, |T k i t - tr i t| ∂μ) atTop (𝓝 0))
    (hrep : ∀ k, ∀ᵐ t ∂μ,
      IntegrableOn (fun z => F k (t, z)) (Ioo (-ε) ε) ∧
      IntegrableOn (fun z => D k (t, z)) (Ioo (-ε) ε) ∧
      ∃ q : ℝ → ℝ,
        q =ᵐ[volume.restrict (Ioo (-ε) ε)] (fun z => F k (t, z)) ∧
        ContinuousOn q (Icc (-ε) ε) ∧
        (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
          q z₂ - q z₁ = ∫ z in z₁..z₂, D k (t, z)) ∧
        q ε = T k 0 t ∧ q (-ε) = T k 1 t) :
    ∀ᵐ t ∂μ, ∀ w : ℝ → ℝ,
      IntegrableOn (fun z => f (t, z)) (Ioo (-ε) ε) →
      IntegrableOn (fun z => d (t, z)) (Ioo (-ε) ε) →
      w =ᵐ[volume.restrict (Ioo (-ε) ε)] (fun z => f (t, z)) →
      ContinuousOn w (Icc (-ε) ε) →
      (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
        w z₂ - w z₁ = ∫ z in z₁..z₂, d (t, z)) →
      w ε = tr 0 t ∧ w (-ε) = tr 1 t := by
  let ν := volume.restrict (Ioo (-ε) ε)
  let A : ℕ → α → ℝ := fun k t => ∫ z, |f (t, z) - F k (t, z)| ∂ν
  let B : ℕ → α → ℝ := fun k t => ∫ z, |d (t, z) - D k (t, z)| ∂ν
  let err : ℕ → α → ℝ := fun k t =>
    (2 * ε)⁻¹ * A k t + B k t + |T k 0 t - tr 0 t| + |T k 1 t - tr 1 t|
  have hA (k : ℕ) : Integrable (A k) μ := by
    simpa only [Real.norm_eq_abs] using (hF k).integral_norm_prod_left
  have hB (k : ℕ) : Integrable (B k) μ := by
    simpa only [Real.norm_eq_abs] using (hD k).integral_norm_prod_left
  have herr (k : ℕ) : Integrable (err k) μ :=
    (((hA k).const_mul _).add (hB k) |>.add (hT k 0).abs).add (hT k 1).abs
  have hAp (k : ℕ) (t : α) : 0 ≤ A k t := integral_nonneg fun _ => abs_nonneg _
  have hBp (k : ℕ) (t : α) : 0 ≤ B k t := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ (2 * ε)⁻¹ := inv_nonneg.mpr (by positivity)
  have herrp (k : ℕ) (t : α) : 0 ≤ err k t :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC (hAp k t)) (hBp k t))
      (abs_nonneg _)) (abs_nonneg _)
  have hAlim : Tendsto (fun k => ∫ t, A k t ∂μ) atTop (𝓝 0) := by
    have heq (k : ℕ) : (∫ t, A k t ∂μ) =
        ∫ p, |f p - F k p| ∂μ.prod ν := by
      exact (integral_prod _ (hF k).abs).symm
    simpa only [heq] using hFlim
  have hBlim : Tendsto (fun k => ∫ t, B k t ∂μ) atTop (𝓝 0) := by
    have heq (k : ℕ) : (∫ t, B k t ∂μ) =
        ∫ p, |d p - D k p| ∂μ.prod ν := by
      exact (integral_prod _ (hD k).abs).symm
    simpa only [heq] using hDlim
  have helim : Tendsto (fun k => ∫ t, err k t ∂μ) atTop (𝓝 0) := by
    have heq (k : ℕ) : (∫ t, err k t ∂μ) =
        (2 * ε)⁻¹ * (∫ t, A k t ∂μ) + (∫ t, B k t ∂μ) +
          (∫ t, |T k 0 t - tr 0 t| ∂μ) + ∫ t, |T k 1 t - tr 1 t| ∂μ := by
      dsimp only [err]
      rw [integral_add (f := fun t => (2 * ε)⁻¹ * A k t + B k t + |T k 0 t - tr 0 t|)
          (g := fun t => |T k 1 t - tr 1 t|)
          (((hA k).const_mul _).add (hB k) |>.add (hT k 0).abs) (hT k 1).abs,
        integral_add (f := fun t => (2 * ε)⁻¹ * A k t + B k t)
          (g := fun t => |T k 0 t - tr 0 t|) (((hA k).const_mul _).add (hB k)) (hT k 0).abs,
        integral_add ((hA k).const_mul _) (hB k), integral_const_mul]
    simpa only [heq, mul_zero, add_zero] using
      (((hAlim.const_mul ((2 * ε)⁻¹)).add hBlim).add (hTlim 0)).add (hTlim 1)
  exact (section4TraceFibre_exists_subseq_ae_tendsto_zero_of_integral_tendsto_zero herr herrp helim).elim
    fun ns hns => by
      have hreps : ∀ᵐ t ∂μ, ∀ k, _ := ae_all_iff.mpr hrep
      filter_upwards [hns.2, hreps] with t ht hn
      intro w hf hd hw hc hFTC
      have hb (i : Fin 2) (k : ℕ) :
          |w (if i = 0 then ε else -ε) - tr i t| ≤ err (ns k) t := by
        rcases hn (ns k) with ⟨hfk, hdk, q, hq, hqc, hqFTC, hqtop, hqbot⟩
        have hz : (if i = 0 then ε else -ε) ∈ Icc (-ε) ε := by
          split_ifs <;> constructor <;> linarith only [hε]
        have hcomp := section4TraceFibre_interval_representative_difference_bound hε hf hfk hd hdk
          hw hq hc hqc hFTC hqFTC _ hz
        have hqend : q (if i = 0 then ε else -ε) = T (ns k) i t := by
          fin_cases i
          · exact hqtop
          · exact hqbot
        have htri := abs_sub_le (w (if i = 0 then ε else -ε))
          (q (if i = 0 then ε else -ε)) (tr i t)
        rw [hqend] at htri hcomp
        have hnonneg0 := abs_nonneg (T (ns k) 0 t - tr 0 t)
        have hnonneg1 := abs_nonneg (T (ns k) 1 t - tr 1 t)
        dsimp only [err, A, B, ν]
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · exact (htri.trans (add_le_add hcomp (le_refl _))).trans
            (le_add_of_nonneg_right hnonneg1)
        · exact (htri.trans (add_le_add hcomp (le_refl _))).trans
            (add_le_add (le_add_of_nonneg_right hnonneg0) (le_refl _))
      have heq (i : Fin 2) : w (if i = 0 then ε else -ε) = tr i t := by
        have hle : |w (if i = 0 then ε else -ε) - tr i t| ≤ 0 :=
          ge_of_tendsto ht (Filter.Eventually.of_forall (hb i))
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      exact ⟨by simpa only [ite_true] using heq 0,
        by simpa only [one_ne_zero, ite_false] using heq 1⟩

end PaperFormalization.Internal

end
