module

public import PaperFormalization.Internal.GraphAreaLinear
public import PaperFormalization.Internal.GraphAreaBasic
public import PaperFormalization.Internal.GraphAreaPartition
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# The C¹ scalar graph area formula

On each approximately linear piece, compare the nonlinear and linear graph
images by the Hausdorff Lipschitz bounds in both directions. The exact linear
factor and continuity of the Jacobian give a common factor `(1 + δ)^(d + 1)`.
Countable additivity and passage to `δ = 0` give equality, including infinite
area. No uniform continuity of the derivative on the whole domain is required.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff Function
namespace PaperFormalization.Internal
-- Constant-slope area formula, including translation and height offset.
theorem euclideanHausdorffMeasure_graphAreaParam_linear
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanHausdorffMeasure d : Measure F) (graphAreaParam a Q c w '' A) =
      ENNReal.ofReal (Real.sqrt (1 + ‖w‖ ^ 2)) * volume A := by
  let b := a + Q.symm (WithLp.toLp 2 (0, c))
  have hf : graphAreaParam a Q c w = fun t => b + graphAreaLinearMap Q w t := by
    funext t
    dsimp only [graphAreaParam, b]
    rw [graphAreaLinearMap_apply, add_assoc, ← map_add, ← WithLp.toLp_add]
    simp
  rw [hf, ← Set.image_image]
  rw [(isometry_add_left b).euclideanHausdorffMeasure_image]
  simpa only [finrank_euclideanSpace, Fintype.card_fin,
    normDet_graphAreaLinearMap] using
    (graphAreaLinearMap Q w).euclideanHausdorffMeasure_image_eq_normDet_mul_volume A

-- Two-sided measure comparison on one approximately linear piece.
theorem graphAreaParam_measure_comparison
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ≥0}
    (hφ : ApproximatesLinearOn φ w A δ) :
    (euclideanHausdorffMeasure d : Measure F) (graphAreaParam a Q c φ '' A) ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ d *
        (ENNReal.ofReal (Real.sqrt (1 + ‖w‖ ^ 2)) * volume A) ∧
    ENNReal.ofReal (Real.sqrt (1 + ‖w‖ ^ 2)) * volume A ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ d *
        (euclideanHausdorffMeasure d : Measure F) (graphAreaParam a Q c φ '' A) := by
  simp_rw [← euclideanHausdorffMeasure_graphAreaParam_linear a Q c w A]
  constructor
  · apply euclideanHausdorffMeasure_image_le_of_norm_sub_le d
      (graphAreaParam_injective a Q c w)
    intro x hx y hy
    exact (graphAreaParam_norm_sub_le_of_approximatesLinearOn a Q c hφ hx hy).1
  · apply euclideanHausdorffMeasure_image_le_of_norm_sub_le d
      (graphAreaParam_injective a Q c φ)
    intro x hx y hy
    exact (graphAreaParam_norm_sub_le_of_approximatesLinearOn a Q c hφ hx hy).2

-- The C¹ area formula on every measurable subset of the open parameter domain.
theorem euclideanHausdorffMeasure_graphAreaParam_image
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U A : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) :
    (euclideanHausdorffMeasure d : Measure F) (graphAreaParam a Q c φ '' A) =
      ∫⁻ t in A, ENNReal.ofReal (graphAreaJacobian φ t) := by
  classical
  let Φ := graphAreaParam a Q c φ
  let J := fun t => ENNReal.ofReal (graphAreaJacobian φ t)
  let μ : Measure F := euclideanHausdorffMeasure d
  have hΦ : ContinuousOn Φ U := continuousOn_const.add
    (Q.symm.continuous.comp_continuousOn
      ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
        (continuousOn_id.prodMk (continuousOn_const.add hφ.continuousOn))))
  have hΦinj : Function.Injective Φ := graphAreaParam_injective a Q c φ
  have hbounds : ∀ δ : ℝ≥0, 0 < δ →
      μ (Φ '' A) ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (d + 1) * (∫⁻ t in A, J t) ∧
      (∫⁻ t in A, J t) ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (d + 1) * μ (Φ '' A) := by
    intro δ hδ
    obtain ⟨P, x, hPm, hPd, hPeq, hPU, hPa, hPJ⟩ :=
      exists_partition_graphArea hU hφ hA hAU hδ
    let K : ℝ≥0∞ := (1 + δ : ℝ≥0)
    have hK : K ≠ ⊤ := ENNReal.coe_ne_top
    have hcoef : ENNReal.ofReal (1 + (δ : ℝ)) = K := by
      simpa only [NNReal.coe_add, NNReal.coe_one] using
        (ENNReal.ofReal_coe_nnreal (p := 1 + δ))
    have hPI : ∀ k, MeasurableSet (Φ '' P k) := fun k =>
      (hPm k).image_of_continuousOn_injOn (hΦ.mono (hPU k)) hΦinj.injOn
    have hPId : Pairwise (Disjoint on fun k => Φ '' P k) := fun k l hkl =>
      Set.disjoint_image_of_injective hΦinj (hPd hkl)
    have hsumμ : μ (Φ '' A) = ∑' k, μ (Φ '' P k) := by
      rw [← hPeq, Set.image_iUnion, measure_iUnion hPId hPI]
    have hsumJ : (∫⁻ t in A, J t) = ∑' k, ∫⁻ t in P k, J t := by
      rw [← hPeq, lintegral_iUnion hPm hPd]
    have hpiece : ∀ k,
        μ (Φ '' P k) ≤ K ^ (d + 1) * (∫⁻ t in P k, J t) ∧
        (∫⁻ t in P k, J t) ≤ K ^ (d + 1) * μ (Φ '' P k) := by
      intro k
      have hm := graphAreaParam_measure_comparison a Q c (hPa k)
      let j := ENNReal.ofReal (graphAreaJacobian φ (x k))
      have hJlo : j * volume (P k) ≤ K * (∫⁻ t in P k, J t) := by
        rw [← setLIntegral_const, ← lintegral_const_mul' K J hK]
        apply setLIntegral_mono' (hPm k)
        intro t ht
        exact (ENNReal.ofReal_le_ofReal (hPJ k t ht).1).trans_eq (by
          rw [ENNReal.ofReal_mul (by positivity), hcoef])
      have hJhi : (∫⁻ t in P k, J t) ≤ K * (j * volume (P k)) := by
        rw [← setLIntegral_const, ← lintegral_const_mul' K (fun _ => j) hK]
        apply setLIntegral_mono' (hPm k)
        intro t ht
        exact (ENNReal.ofReal_le_ofReal (hPJ k t ht).2).trans_eq (by
          rw [ENNReal.ofReal_mul (by positivity), hcoef])
      change μ (Φ '' P k) ≤ K ^ d * (j * volume (P k)) ∧
        j * volume (P k) ≤ K ^ d * μ (Φ '' P k) at hm
      constructor
      · calc
          μ (Φ '' P k) ≤ K ^ d * (j * volume (P k)) := hm.1
          _ ≤ K ^ d * (K * (∫⁻ t in P k, J t)) := mul_le_mul_right hJlo _
          _ = K ^ (d + 1) * (∫⁻ t in P k, J t) := by rw [pow_succ, mul_assoc]
      · calc
          (∫⁻ t in P k, J t) ≤ K * (j * volume (P k)) := hJhi
          _ ≤ K * (K ^ d * μ (Φ '' P k)) := mul_le_mul_right hm.2 _
          _ = K ^ (d + 1) * μ (Φ '' P k) := by rw [pow_succ]; ac_rfl
    constructor
    · rw [hsumμ, hsumJ, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun k => (hpiece k).1)
    · rw [hsumμ, hsumJ, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (fun k => (hpiece k).2)
  have hlim : Tendsto (fun δ : ℝ≥0 => ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (d + 1))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ≥0 => ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (d + 1)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · have ht := ENNReal.Tendsto.mul_const hlim (b := ∫⁻ t in A, J t) (Or.inl one_ne_zero)
    simp only [one_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hbounds δ hδ).1
  · have ht := ENNReal.Tendsto.mul_const hlim (b := μ (Φ '' A)) (Or.inl one_ne_zero)
    simp only [one_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hbounds δ hδ).2

end PaperFormalization.Internal
