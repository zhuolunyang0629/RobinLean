module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# L² and H¹ convergence tools for the positive-part trace identity

The dominated convergence statement works for arbitrary measures, including
restricted volume and the boundary Hausdorff measure.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology ENNReal

namespace PaperFormalization.Internal

/-- An L² majorant and almost everywhere convergence to zero imply convergence
of the real L² seminorms, for any measure. -/
theorem trace_positive_part_tendsto_dominated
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


/-- Representative L² errors characterize convergence of actual L² classes. -/
theorem trace_positive_part_tendsto_lp
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {V : ℕ → Lp E 2 μ} {v : Lp E 2 μ}
    {F : ℕ → α → E} {f : α → E}
    (hV : ∀ k, (V k : α → E) =ᵐ[μ] F k) (hv : (v : α → E) =ᵐ[μ] f) :
    Tendsto V atTop (𝓝 v) ↔
      Tendsto (fun k => (eLpNorm (fun x => F k x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have heq (k : ℕ) : dist (V k) v = (eLpNorm (fun x => F k x - f x) 2 μ).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hV k).sub hv))
  simp only [heq]


/-- Convergence of the two L² components implies H¹ convergence. -/
theorem trace_positive_part_tendsto_h1
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {W : ℕ → h1_subspace Ω} {u : h1_subspace Ω}
    (hs : Tendsto (fun k => (W k).val.fst) atTop (𝓝 u.val.fst))
    (hg : Tendsto (fun k => (W k).val.snd) atTop (𝓝 u.val.snd)) :
    Tendsto W atTop (𝓝 u) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdist (k : ℕ) : dist (W k) u =
      Real.sqrt (dist (W k).val.fst u.val.fst ^ 2 + dist (W k).val.snd u.val.snd ^ 2) :=
    WithLp.prod_dist_eq_of_L2 _ _
  simpa only [hdist, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_zero] using
    (((tendsto_iff_dist_tendsto_zero.mp hs).pow 2).add
      ((tendsto_iff_dist_tendsto_zero.mp hg).pow 2)).sqrt



/-- Bounded-derivative approximations of the positive part converge in L². -/
theorem trace_positive_part_tendsto_values
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) {G : ℕ → ℝ → ℝ}
    (hG : ∀ n, ContDiff ℝ 1 (G n) ∧ G n 0 = 0 ∧ ∀ t, ‖deriv (G n) t‖ ≤ 1)
    (hlim : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (max t 0))) :
    Tendsto (fun n => (eLpNorm (fun x => G n (f x) - max (f x) 0) 2 μ).toReal)
      atTop (𝓝 0) := by
  have hLip (n : ℕ) : LipschitzWith 1 (G n) :=
    lipschitzWith_of_nnnorm_deriv_le (hG n).1.differentiable_one
      (fun t => by exact_mod_cast (hG n).2.2 t)
  apply trace_positive_part_tendsto_dominated
    (fun n => (((hLip n).comp_memLp (hG n).2.1 hf).sub hf.pos_part).aestronglyMeasurable)
    (hf.norm.add hf.pos_part.norm)
  · intro n
    apply Eventually.of_forall
    intro x
    apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    change ‖G n (f x)‖ ≤ ‖f x‖
    simpa only [(hG n).2.1, sub_zero, NNReal.coe_one, one_mul] using
      (hLip n).norm_sub_le (f x) 0
  · exact Eventually.of_forall (fun x => by
      simpa only [Pi.sub_apply, Function.comp_apply, sub_self] using (hlim (f x)).sub_const (max (f x) 0))


end PaperFormalization.Internal

end
