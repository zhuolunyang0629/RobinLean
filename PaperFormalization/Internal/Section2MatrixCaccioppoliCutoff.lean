module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperFormalization.Internal.H1Cutoff
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! GT 8.36 route, matrix Hölder estimate, Caccioppoli helpers: the fixed cutoff profile, smooth multipliers on `H¹(W)`, the Caccioppoli
test `η²u`, pointwise absorption and integrability bookkeeping. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The fixed cutoff profile used for the Caccioppoli estimate (chosen before the centre). -/
theorem section2_matrix_caccioppoli_bump (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ η₀ : 𝔼 n → ℝ, ∃ L : ℝ, 0 ≤ L ∧ ContDiff ℝ ∞ η₀ ∧ (∀ y, 0 ≤ η₀ y ∧ η₀ y ≤ 1) ∧
      (∀ y, ‖y‖ ≤ 2 * r → η₀ y = 1) ∧ (∀ y, 3 * r ≤ ‖y‖ → η₀ y = 0) ∧
      (∀ y, 3 * r < ‖y‖ → gradient η₀ y = 0) ∧ (∀ y, ‖gradient η₀ y‖ ≤ L) := by
  let f : ContDiffBump (0 : 𝔼 n) := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  have hf1 : ContDiff ℝ 1 (f : 𝔼 n → ℝ) := (f.contDiff (n := ⊤)).of_le (by simp)
  have hgc : Continuous (gradient (f : 𝔼 n → ℝ)) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp
      (hf1.continuous_fderiv one_ne_zero)
  have hgs : HasCompactSupport (gradient (f : 𝔼 n → ℝ)) :=
    (f.hasCompactSupport.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (𝔼 n)).symm)
  obtain ⟨L, hL⟩ := hgc.bounded_above_of_compact_support hgs
  refine ⟨f, L, (norm_nonneg _).trans (hL 0), f.contDiff, fun y => ⟨f.nonneg, f.le_one⟩,
    ?_, ?_, ?_, hL⟩
  · intro y hy
    exact f.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  · intro y hy
    exact f.zero_of_le_dist (by simpa only [dist_zero_right] using hy)
  · intro y hy
    apply Section2Adequacy.gradient_zero_of_not_mem_tsupport
    rw [f.tsupport_eq]
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

theorem section2_matrix_caccioppoli_gradient_translate {n : ℕ} (η₀ : 𝔼 n → ℝ) (x₀ x : 𝔼 n) :
    gradient (fun y => η₀ (y - x₀)) x = gradient η₀ (x - x₀) := by
  show (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ (fun y => η₀ (y - x₀)) x) =
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ η₀ (x - x₀))
  rw [fderiv_comp_sub]

theorem section2_matrix_caccioppoli_gradient_sq {n : ℕ} {η : 𝔼 n → ℝ} {x : 𝔼 n}
    (hd : DifferentiableAt ℝ η x) :
    gradient (fun y => η y * η y) x = (2 * η x) • gradient η x := by
  show (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ (fun y => η y * η y) x) =
    (2 * η x) • (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ η x)
  rw [fderiv_fun_mul hd hd]
  simp [two_mul, add_smul]

/-- Smooth compactly supported multipliers preserve `H¹(W)`, with the product-rule gradient. -/
theorem section2_matrix_caccioppoli_cutoff {n : ℕ} {W : 𝒪 n} (u : ↥(Sobolev.h1_subspace W))
    {χ : 𝔼 n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => χ x * (u.val.fst : 𝔼 n → ℝ) x) 2 (volume.restrict (W : Set (𝔼 n))) ∧
    MemLp (fun x => χ x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient χ x) 2
      (volume.restrict (W : Set (𝔼 n))) ∧
    has_weak_gradient_on W (fun x => χ x * (u.val.fst : 𝔼 n → ℝ) x)
      (fun x => χ x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient χ x) := by
  have hu : mem_h1_on W (u.val.fst : 𝔼 n → ℝ) :=
    ⟨Lp.memLp _, u.val.snd, Lp.memLp _, u.property⟩
  obtain ⟨hf2, g', hg', hfg'⟩ := mem_h1_on_mul_contDiff_of_hasCompactSupport hu hχ hχc
  have hG := has_weak_gradient_on_mul_contDiff
    (show has_weak_gradient_on W u.val.fst u.val.snd from u.property) hχ
  exact ⟨hf2, hg'.ae_eq (ae_eq_of_has_weak_gradient_on hfg' hG), hG⟩

/-- The Caccioppoli test `η² u` as an `H¹(W)` element with its explicit gradient. -/
theorem section2_matrix_caccioppoli_test {n : ℕ} {W : 𝒪 n} (u : ↥(Sobolev.h1_subspace W))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (W : Set (𝔼 n))]
        (fun x => η x * η x * (u.val.fst : 𝔼 n → ℝ) x) ∧
      (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (W : Set (𝔼 n))]
        (fun x => (η x * η x) • (u.val.snd : 𝔼 n → 𝔼 n) x +
          ((u.val.fst : 𝔼 n → ℝ) x * (2 * η x)) • gradient η x) := by
  have hχ : ContDiff ℝ ∞ (fun y => η y * η y) := hη.mul hη
  have hχc : HasCompactSupport (fun y => η y * η y) := hηc.mul_left
  obtain ⟨hf2, hG2, hG⟩ := section2_matrix_caccioppoli_cutoff u hχ hχc
  have hgrad : ∀ x, gradient (fun y => η y * η y) x = (2 * η x) • gradient η x := fun x =>
    section2_matrix_caccioppoli_gradient_sq (hη.differentiable (by simp) x)
  have hform : (fun x => (η x * η x) • (u.val.snd : 𝔼 n → 𝔼 n) x +
        (u.val.fst : 𝔼 n → ℝ) x • gradient (fun y => η y * η y) x) =
      (fun x => (η x * η x) • (u.val.snd : 𝔼 n → 𝔼 n) x +
          ((u.val.fst : 𝔼 n → ℝ) x * (2 * η x)) • gradient η x) := by
    funext x
    rw [hgrad x, smul_smul]
  rw [hform] at hG hG2
  have hf2' : MemLp (fun x => η x * η x * (u.val.fst : 𝔼 n → ℝ) x) 2
      (volume.restrict (W : Set (𝔼 n))) := hf2
  exact ⟨⟨WithLp.toLp 2 (hf2'.toLp _, hG2.toLp _),
    (has_weak_gradient_on_congr_ae hf2'.coeFn_toLp hG2.coeFn_toLp).mpr hG⟩,
    hf2'.coeFn_toLp, hG2.coeFn_toLp⟩

/-- Pointwise absorption: `e²g² + 2eat ≥ ½e²g² − 2a²h²` when `|t| ≤ gh`. -/
theorem section2_matrix_caccioppoli_pointwise (e a t g h : ℝ) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hh : 0 ≤ h) (ht : |t| ≤ g * h) :
    1 / 2 * (e * e * g ^ 2) - 2 * (a ^ 2 * h ^ 2) ≤ e * e * g ^ 2 + a * (2 * e * t) := by
  have h1 : |e * a * t| ≤ e * |a| * (g * h) := by
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg he (abs_nonneg a))
  have h2 := neg_abs_le (e * a * t)
  have h3 := sq_nonneg (e * g - 2 * |a| * h)
  have h4 : |a| ^ 2 = a ^ 2 := sq_abs a
  nlinarith [h1, h2, h3, h4]

theorem section2_matrix_caccioppoli_eLpNorm_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

theorem section2_matrix_caccioppoli_int1 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {G : α → E} (hG : MemLp G 2 μ) {η : α → ℝ}
    (hηm : AEStronglyMeasurable η μ) (hη : ∀ y, |η y| ≤ 1) :
    Integrable (fun x => η x * η x * ‖G x‖ ^ 2) μ := by
  refine Integrable.mono' ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG)
    ((hηm.mul hηm).mul (hG.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖G x‖ ^ 2)]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_mul (hη x) (hη x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem section2_matrix_caccioppoli_int2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {a : α → ℝ} (ha : MemLp a 2 μ) {D : α → E}
    (hD : AEStronglyMeasurable D μ) {L : ℝ} (hL : ∀ y, ‖D y‖ ≤ L) :
    Integrable (fun x => a x ^ 2 * ‖D x‖ ^ 2) μ := by
  refine Integrable.mono'
    (((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).const_mul (L ^ 2))
    ((ha.aestronglyMeasurable.pow 2).mul (hD.norm.pow 2)) (ae_of_all _ fun x => ?_)
  have h1 : ‖D x‖ ^ 2 ≤ L ^ 2 := by
    have := hL x
    have := norm_nonneg (D x)
    nlinarith
  rw [Real.norm_eq_abs (a x ^ 2 * ‖D x‖ ^ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ a x ^ 2 * ‖D x‖ ^ 2), Real.norm_eq_abs (a x), sq_abs,
    mul_comm (L ^ 2)]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The test `η²u` vanishes outside `B̄(x₀,3r)`. -/
theorem section2_matrix_caccioppoli_vanish {n : ℕ} {W : 𝒪 n} {x₀ : 𝔼 n} {r : ℝ} {η : 𝔼 n → ℝ}
    (hη0 : ∀ y, y ∉ Metric.ball x₀ (3 * r) → η y = 0) {a f : 𝔼 n → ℝ}
    (hv : f =ᵐ[volume.restrict (W : Set (𝔼 n))] fun x => η x * η x * a x) :
    f =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 := by
  have h1 := (ae_restrict_iff' W.isOpen.measurableSet).mp hv
  refine (ae_restrict_iff' (W.isOpen.measurableSet.diff
    Metric.isClosed_closedBall.measurableSet)).mpr ?_
  filter_upwards [h1] with x hx hxs
  have h0 : η x = 0 := hη0 x fun h => hxs.2 (Metric.ball_subset_closedBall h)
  have hx' : f x = η x * η x * a x := hx hxs.1
  rw [hx', h0]
  simp

/-- The test `η²u` is bounded by `Ku`. -/
theorem section2_matrix_caccioppoli_vbound {n : ℕ} {W : 𝒪 n} {x₀ : 𝔼 n} {r : ℝ} (hr : 0 < r)
    {η : 𝔼 n → ℝ} (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη0 : ∀ y, y ∉ Metric.ball x₀ (3 * r) → η y = 0) {a f : 𝔼 n → ℝ} {Ku : ℝ} (hKu : 0 ≤ Ku)
    (hub : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), x ∈ Metric.ball x₀ (4 * r) → |a x| ≤ Ku)
    (hv : f =ᵐ[volume.restrict (W : Set (𝔼 n))] fun x => η x * η x * a x) :
    ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), |f x| ≤ Ku := by
  filter_upwards [hv, hub] with x hx hxb
  have hx' : f x = η x * η x * a x := hx
  rw [hx']
  by_cases hxB : x ∈ Metric.ball x₀ (4 * r)
  · have h2 := hxb hxB
    have h3 := hη01 x
    have h4 : η x * η x ≤ 1 := by nlinarith [h3.1, h3.2]
    have h5 : 0 ≤ η x * η x := mul_nonneg h3.1 h3.1
    rw [abs_mul, abs_of_nonneg h5]
    calc η x * η x * |a x| ≤ 1 * Ku := mul_le_mul h4 h2 (abs_nonneg _) zero_le_one
      _ = Ku := one_mul _
  · have h0 : η x = 0 := hη0 x fun h => hxB (Metric.ball_subset_ball (by linarith) h)
    simp only [h0, zero_mul, abs_zero]
    exact hKu

end PaperFormalization.Internal

end
