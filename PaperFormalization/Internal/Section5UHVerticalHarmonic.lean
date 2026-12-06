module

public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: a smooth weakly harmonic function has vanishing Laplacian, and its directional
derivatives are harmonic. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section5_vd_two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first
  | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
  | exact WithTop.coe_le_coe.mpr le_top
  | simp
  | decide

theorem section5_vd_one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first
  | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  | exact WithTop.coe_le_coe.mpr le_top
  | simp
  | decide

theorem section5_vd_fderiv_dir {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) x) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => fderiv ℝ F y w) x v = fderiv ℝ (fderiv ℝ F) x v w := by
  rw [fderiv_clm_apply hF (differentiableAt_const w)]
  simp

theorem section5_vd_dir_symm {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => fderiv ℝ F y w) x v = fderiv ℝ (fun y => fderiv ℝ F y v) x w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [section5_vd_fderiv_dir hd, section5_vd_fderiv_dir hd]
  exact hF.isSymmSndFDerivAt (by simp) v w

theorem section5_vd_laplacian_eq {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    Laplacian.laplacian F x = ∑ i, fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F (EuclideanSpace.basisFun (Fin n) ℝ)]
  beta_reduce
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, section5_vd_fderiv_dir hd]
  rfl

/-- Directional derivatives of a smooth function with vanishing Laplacian are harmonic. -/
theorem section5_vd_dir_harmonic {W : Set (EuclideanSpace ℝ (Fin n))} (hWo : IsOpen W)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ ∞ V W)
    (hΔ : ∀ x ∈ W, Laplacian.laplacian V x = 0) (e : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicOnNhd (fun x => fderiv ℝ V x e) W := by
  have hV2 : ∀ z ∈ W, ContDiffAt ℝ ∞ V z := fun z hz => hV.contDiffAt (hWo.mem_nhds hz)
  have hdir : ∀ w : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ ∞ (fun y => fderiv ℝ V y w) W :=
    fun w => (hV.fderiv_of_isOpen hWo le_rfl).clm_apply contDiffOn_const
  intro x hx
  refine ⟨((hdir e).contDiffAt (hWo.mem_nhds hx)).of_le section5_vd_two_le_infty, ?_⟩
  filter_upwards [hWo.mem_nhds hx] with y hy
  have hfy : ContDiffAt ℝ 2 (fun y => fderiv ℝ V y e) y :=
    ((hdir e).contDiffAt (hWo.mem_nhds hy)).of_le section5_vd_two_le_infty
  rw [section5_vd_laplacian_eq hfy]
  -- Step 1/2: commute the derivatives
  have hstep : ∀ i, fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ V y e) z (EuclideanSpace.basisFun (Fin n) ℝ i)) y (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) y e := by
    intro i
    have h1 : (fun z => fderiv ℝ (fun y => fderiv ℝ V y e) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᶠ[𝓝 y]
        (fun z => fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z e) := by
      filter_upwards [hWo.mem_nhds hy] with z hz
      exact section5_vd_dir_symm ((hV2 z hz).of_le section5_vd_two_le_infty) (EuclideanSpace.basisFun (Fin n) ℝ i) e
    rw [h1.fderiv_eq]
    exact section5_vd_dir_symm (((hdir (EuclideanSpace.basisFun (Fin n) ℝ i)).contDiffAt (hWo.mem_nhds hy)).of_le
      section5_vd_two_le_infty) (EuclideanSpace.basisFun (Fin n) ℝ i) e
  simp only [hstep]
  -- Step 3: the sum is the derivative of the Laplacian
  have hdiff : ∀ i, DifferentiableAt ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) y := by
    intro i
    have : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) W :=
      ((hdir (EuclideanSpace.basisFun (Fin n) ℝ i)).fderiv_of_isOpen hWo le_rfl).clm_apply contDiffOn_const
    exact (this.contDiffAt (hWo.mem_nhds hy)).differentiableAt (by simp)
  have hsum : ∑ i, fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) y e =
      fderiv ℝ (fun z => ∑ i, fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) y e := by
    rw [fderiv_fun_sum (fun i _ => hdiff i)]
    simp
  rw [hsum]
  have hzero : (fun z => ∑ i, fderiv ℝ (fun w => fderiv ℝ V w (EuclideanSpace.basisFun (Fin n) ℝ i)) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᶠ[𝓝 y]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hWo.mem_nhds hy] with z hz
    rw [← section5_vd_laplacian_eq ((hV2 z hz).of_le section5_vd_two_le_infty), hΔ z hz]
  rw [hzero.fderiv_eq]
  simp

/-- A product of a function with support in an open set `U` and a function continuous on `U`
is continuous. -/
theorem section5_vd_continuous_mul_of_tsupport {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {ψ g : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hs : tsupport ψ ⊆ U)
    (hg : ContinuousOn g U) : Continuous (fun x => ψ x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hψ.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport ψ := fun h => hx (hs h)
    have : (fun x => ψ x * g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact continuousAt_const.congr this.symm

theorem section5_vd_fderiv_expand (Lf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Lf (gradient V x) = ∑ i, Lf (EuclideanSpace.basisFun (Fin n) ℝ i) *
      fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (gradient V x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, real_inner_comm, inner_gradient_left, mul_comm]

/-- Weakly harmonic smooth functions have vanishing Laplacian. -/
theorem section5_vd_laplacian_zero {W : Set (EuclideanSpace ℝ (Fin n))} (hWo : IsOpen W)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ ∞ V W)
    (hweak : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∫ x, fderiv ℝ ψ x (gradient V x) ∂volume.restrict W = 0) :
    ∀ x ∈ W, Laplacian.laplacian V x = 0 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y => fderiv ℝ V y (b i) with hf_def
  have hfi : ∀ i, ContDiffOn ℝ ∞ (f i) W := fun i =>
    (hV.fderiv_of_isOpen hWo le_rfl).clm_apply contDiffOn_const
  have hgi : ∀ i, ContinuousOn (fun y => fderiv ℝ (f i) y (b i)) W := fun i =>
    ((hfi i).continuousOn_fderiv_of_isOpen hWo section5_vd_one_le_infty).clm_apply continuousOn_const
  set L : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ i, fderiv ℝ (f i) y (b i) with hL_def
  have hLeq : ∀ y ∈ W, Laplacian.laplacian V y = L y := fun y hy =>
    section5_vd_laplacian_eq ((hV.contDiffAt (hWo.mem_nhds hy)).of_le section5_vd_two_le_infty)
  have hLc : ContinuousOn L W := continuousOn_finsetSum _ fun i _ => hgi i
  have hint : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∫ x, ψ x • L x = 0 := by
    intro ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le section5_vd_one_le_infty
    have hdψ : ∀ i, Continuous (fun x => fderiv ℝ ψ x (b i)) := fun i =>
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsdψ : ∀ i, tsupport (fun x => fderiv ℝ ψ x (b i)) ⊆ W := fun i =>
      ((tsupport_comp_subset (g := fun Lf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => Lf (b i))
        (by simp) (fderiv ℝ ψ)).trans (tsupport_fderiv_subset ℝ)).trans hs
    have hcdψ : ∀ i, HasCompactSupport (fun x => fderiv ℝ ψ x (b i)) := fun i =>
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun Lf : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => Lf (b i))
        (by simp)
    -- integrability of the three products in each direction
    have hI1 : ∀ i, Integrable (fun x => fderiv ℝ ψ x (b i) * f i x) volume := fun i =>
      (section5_vd_continuous_mul_of_tsupport hWo (hdψ i) (hsdψ i) (hfi i).continuousOn).integrable_of_hasCompactSupport
        ((hcdψ i).mul_right)
    have hI2 : ∀ i, Integrable (fun x => ψ x * fderiv ℝ (f i) x (b i)) volume := fun i =>
      (section5_vd_continuous_mul_of_tsupport hWo hψ.continuous hs (hgi i)).integrable_of_hasCompactSupport
        hc.mul_right
    have hI3 : ∀ i, Integrable (fun x => ψ x * f i x) volume := fun i =>
      (section5_vd_continuous_mul_of_tsupport hWo hψ.continuous hs (hfi i).continuousOn).integrable_of_hasCompactSupport
        hc.mul_right
    have hibp : ∀ i, ∫ x, ψ x * fderiv ℝ (f i) x (b i) = - ∫ x, fderiv ℝ ψ x (b i) * f i x := by
      intro i
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI1 i) (hI2 i) (hI3 i)
        (fun x _ => hψ1.differentiable one_ne_zero x)
        (fun x hx => ((hfi i).differentiableOn (by simp) x (hs hx)).differentiableAt
          (hWo.mem_nhds (hs hx)))
    have hexp : ∀ x, fderiv ℝ ψ x (gradient V x) = ∑ i, fderiv ℝ ψ x (b i) * f i x :=
      fun x => section5_vd_fderiv_expand (fderiv ℝ ψ x) V x
    have hzero_out : ∀ x ∉ W, fderiv ℝ ψ x (gradient V x) = 0 := by
      intro x hx
      have : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hs (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport this]
      simp
    have hW : ∫ x, fderiv ℝ ψ x (gradient V x) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      exact hweak ψ hψ hc hs
    calc ∫ x, ψ x • L x = ∫ x, ∑ i, ψ x * fderiv ℝ (f i) x (b i) := by
          congr 1; funext x; rw [smul_eq_mul, hL_def, Finset.mul_sum]
      _ = ∑ i, ∫ x, ψ x * fderiv ℝ (f i) x (b i) := integral_finsetSum _ fun i _ => hI2 i
      _ = ∑ i, - ∫ x, fderiv ℝ ψ x (b i) * f i x := Finset.sum_congr rfl fun i _ => hibp i
      _ = - ∫ x, ∑ i, fderiv ℝ ψ x (b i) * f i x := by
          rw [integral_finsetSum _ fun i _ => hI1 i, Finset.sum_neg_distrib]
      _ = 0 := by
          rw [← integral_congr_ae (ae_of_all _ hexp), hW, neg_zero]
  have hae := hWo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hLc.locallyIntegrableOn hWo.measurableSet) hint
  have hae' : L =ᵐ[volume.restrict W] (fun _ => (0 : ℝ)) := by
    rw [EventuallyEq, ae_restrict_iff' hWo.measurableSet]
    exact hae
  have heq := Measure.eqOn_open_of_ae_eq hae' hWo hLc continuousOn_const
  intro x hx
  rw [hLeq x hx]
  exact heq hx

end PaperFormalization.Internal
