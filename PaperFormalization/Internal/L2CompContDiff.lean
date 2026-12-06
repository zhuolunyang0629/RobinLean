module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# L² continuity of composition with a bounded-derivative C¹ function

This internal lemma proves continuity in L² for composition and for the
associated derivative-weighted sequence, with no finiteness assumption on the
underlying measure.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PaperFormalization.Internal

private theorem tendsto_eLpNorm_toReal_zero_of_dominated_measure
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : ℕ → α → E} {B : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hB : MemLp B 2 μ)
    (h_bound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 0) := by
  have hf_memLp (n : ℕ) : MemLp (f n) 2 μ := hB.mono' (hf n) (h_bound n)
  have hp_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hp_pos : 0 < (2 : ℝ≥0∞).toReal := ENNReal.toReal_pos hp_zero hp_top
  have hp_inv_pos : 0 < 1 / (2 : ℝ≥0∞).toReal := div_pos zero_lt_one hp_pos
  have hB_fin : (∫⁻ x, ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp_zero hp_top hB.eLpNorm_lt_top).ne
  have h_pow_meas (n : ℕ) :
      AEMeasurable (fun x => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) μ :=
    (hf n).enorm.pow_const _
  have h_pow_bound (n : ℕ) :
      (fun x => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) ≤ᵐ[μ]
        (fun x => ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
    filter_upwards [h_bound n] with x hx
    apply ENNReal.rpow_le_rpow _ hp_pos.le
    exact enorm_le_iff_norm_le.mpr (hx.trans (le_abs_self (B x)))
  have h_pow_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    filter_upwards [h_lim] with x hx
    simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hp_pos] using
      hx.enorm.ennrpow_const (2 : ℝ≥0∞).toReal
  have h_integral :
      Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ)
        atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence'
        (f := fun _ : α => (0 : ℝ≥0∞))
        (fun x => ‖B x‖ₑ ^ (2 : ℝ≥0∞).toReal)
        h_pow_meas h_pow_bound hB_fin h_pow_lim)
  have h_formula (n : ℕ) :
      eLpNorm (f n) 2 μ =
        (∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^
          (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
      (hf_memLp n).aestronglyMeasurable
  have h_norm : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
    simpa only [h_formula, ENNReal.zero_rpow_of_pos hp_inv_pos] using
      h_integral.ennrpow_const (1 / (2 : ℝ≥0∞).toReal)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_norm

theorem tendsto_l2_comp_contDiff_one
    {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k, MemLp (u k) 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (hu₀ : MemLp u₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hu_lim : Tendsto (fun k ↦ (eLpNorm (fun x ↦ u k x - u₀ x) 2 μ).toReal) atTop (𝓝 0))
    (hg_lim : Tendsto (fun k ↦ (eLpNorm (fun x ↦ g k x - g₀ x) 2 μ).toReal) atTop (𝓝 0))
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hD : ∀ t, ‖deriv G t‖ ≤ 1) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ G (u k x) - G (u₀ x)) 2 μ).toReal) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ deriv G (u k x) • g k x - deriv G (u₀ x) • g₀ x) 2 μ).toReal)
      atTop (𝓝 0) := by
  let U (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u k x - u₀ x
  let V (k : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => g k x - g₀ x
  let F (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := fun x => G (u k x) - G (u₀ x)
  let A (k : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => deriv G (u k x) • (g k x - g₀ x)
  let B (k : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => (deriv G (u k x) - deriv G (u₀ x)) • g₀ x
  let H (k : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => deriv G (u k x) • g k x - deriv G (u₀ x) • g₀ x
  have hGderiv : Continuous (deriv G) := hG.continuous_deriv_one
  have hLip : LipschitzWith 1 G :=
    lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by norm_num)) fun t => by
      exact_mod_cast hD t
  have hU_mem (k : ℕ) : MemLp (U k) 2 μ := by
    exact (hu k).sub hu₀
  have hV_mem (k : ℕ) : MemLp (V k) 2 μ := by
    exact (hg k).sub hg₀
  have hU_eLp : Tendsto (fun k => eLpNorm (U k) 2 μ) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal_zero_iff (fun k => (hU_mem k).eLpNorm_ne_top)).mp hu_lim
  have hV_eLp : Tendsto (fun k => eLpNorm (V k) 2 μ) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal_zero_iff (fun k => (hV_mem k).eLpNorm_ne_top)).mp hg_lim
  have hU_measure : TendstoInMeasure μ u atTop u₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hU_eLp
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    exact (hG.continuous.comp_aestronglyMeasurable (hu k).aestronglyMeasurable).sub
      (hG.continuous.comp_aestronglyMeasurable hu₀.aestronglyMeasurable)
  have hF_bound (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ ‖U k x‖ := by
    filter_upwards with x
    dsimp [F, U]
    simpa using hLip.norm_sub_le (u k x) (u₀ x)
  have hF_mem (k : ℕ) : MemLp (F k) 2 μ :=
    (hU_mem k).norm.mono' (hF_meas k) (hF_bound k)
  have hF_norm (k : ℕ) : eLpNorm (F k) 2 μ ≤ eLpNorm (U k) 2 μ := by
    exact eLpNorm_mono_ae (hF_meas k) (hF_bound k)
  have hF_real : Tendsto (fun k => (eLpNorm (F k) 2 μ).toReal) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
    · intro k
      exact ENNReal.toReal_nonneg
    · intro k
      exact ENNReal.toReal_mono (hU_mem k).eLpNorm_ne_top (hF_norm k)
  have hA_meas (k : ℕ) : AEStronglyMeasurable (A k) μ := by
    exact (hGderiv.comp_aestronglyMeasurable (hu k).aestronglyMeasurable).smul
      ((hg k).aestronglyMeasurable.sub hg₀.aestronglyMeasurable)
  have hA_bound (k : ℕ) : ∀ᵐ x ∂μ, ‖A k x‖ ≤ ‖V k x‖ := by
    filter_upwards with x
    dsimp [A, V]
    rw [norm_smul]
    calc
      ‖deriv G (u k x)‖ * ‖g k x - g₀ x‖ ≤ 1 * ‖g k x - g₀ x‖ :=
        mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
      _ = ‖g k x - g₀ x‖ := one_mul _
  have hA_mem (k : ℕ) : MemLp (A k) 2 μ :=
    (hV_mem k).norm.mono' (hA_meas k) (hA_bound k)
  have hA_norm (k : ℕ) : eLpNorm (A k) 2 μ ≤ eLpNorm (V k) 2 μ := by
    exact eLpNorm_mono_ae (hA_meas k) (hA_bound k)
  have hA_real : Tendsto (fun k => (eLpNorm (A k) 2 μ).toReal) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_lim
    · intro k
      exact ENNReal.toReal_nonneg
    · intro k
      exact ENNReal.toReal_mono (hV_mem k).eLpNorm_ne_top (hA_norm k)
  have hB_meas (k : ℕ) : AEStronglyMeasurable (B k) μ := by
    exact ((hGderiv.comp_aestronglyMeasurable (hu k).aestronglyMeasurable).sub
      (hGderiv.comp_aestronglyMeasurable hu₀.aestronglyMeasurable)).smul
      hg₀.aestronglyMeasurable
  have hB_bound (k : ℕ) : ∀ᵐ x ∂μ, ‖B k x‖ ≤ 2 * ‖g₀ x‖ := by
    filter_upwards with x
    dsimp [B]
    rw [norm_smul]
    calc
      ‖deriv G (u k x) - deriv G (u₀ x)‖ * ‖g₀ x‖ ≤
          (‖deriv G (u k x)‖ + ‖deriv G (u₀ x)‖) * ‖g₀ x‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (1 + 1) * ‖g₀ x‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hD (u k x), hD (u₀ x)]) (norm_nonneg _)
      _ = 2 * ‖g₀ x‖ := by norm_num
  have hB_majorant : MemLp (fun x => 2 * ‖g₀ x‖) 2 μ := hg₀.norm.const_mul 2
  have hB_mem (k : ℕ) : MemLp (B k) 2 μ :=
    hB_majorant.mono' (hB_meas k) (hB_bound k)
  have hB_real : Tendsto (fun k => (eLpNorm (B k) 2 μ).toReal) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hxae⟩ := (hU_measure.comp hns).exists_seq_tendsto_ae
    have hB_sub : Tendsto
        (fun n => (eLpNorm (fun x => B (ns (ms n)) x) 2 μ).toReal) atTop (𝓝 0) := by
      apply tendsto_eLpNorm_toReal_zero_of_dominated_measure
      · intro n
        exact hB_meas (ns (ms n))
      · exact hB_majorant
      · intro n
        simpa [B] using hB_bound (ns (ms n))
      · filter_upwards [hxae] with x hx
        have hderiv := hGderiv.continuousAt.tendsto.comp hx
        simpa [B] using (hderiv.sub_const (deriv G (u₀ x))).smul_const (g₀ x)
    refine ⟨ms, ?_⟩
    simpa [Function.comp_def] using hB_sub
  have hsplit (k : ℕ) : H k = A k + B k := by
    funext x
    dsimp [H, A, B]
    simp only [smul_sub, sub_smul]
    abel
  have hH_mem (k : ℕ) : MemLp (H k) 2 μ := by
    rw [hsplit]
    exact (hA_mem k).add (hB_mem k)
  have hH_norm (k : ℕ) : eLpNorm (H k) 2 μ ≤ eLpNorm (A k) 2 μ + eLpNorm (B k) 2 μ := by
    rw [hsplit]
    exact eLpNorm_add_le (by norm_num) 
  have hH_real_bound (k : ℕ) :
      (eLpNorm (H k) 2 μ).toReal ≤ (eLpNorm (A k) 2 μ).toReal + (eLpNorm (B k) 2 μ).toReal := by
    calc
      (eLpNorm (H k) 2 μ).toReal ≤
          (eLpNorm (A k) 2 μ + eLpNorm (B k) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨(hA_mem k).eLpNorm_ne_top, (hB_mem k).eLpNorm_ne_top⟩) (hH_norm k)
      _ = (eLpNorm (A k) 2 μ).toReal + (eLpNorm (B k) 2 μ).toReal :=
        ENNReal.toReal_add (hA_mem k).eLpNorm_ne_top (hB_mem k).eLpNorm_ne_top
  have hH_real : Tendsto (fun k => (eLpNorm (H k) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hA_real.add hB_real) (fun k => by
          simpa only [zero_add] using
            (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm (H k) 2 μ).toReal)) hH_real_bound)
  simpa [F, H] using And.intro hF_real hH_real


end PaperFormalization.Internal

end
