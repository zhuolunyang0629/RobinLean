module

public import PaperFormalization.Internal.GT836NormalLiftSmoothing
public import PaperFormalization.Internal.GT836NormalLiftCancellation
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Scale derivative kernel for the variable-scale lift -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- The infinitesimal generator of the positive-scale rescaled kernel. -/
@[expose] noncomputable def gt836_scaleKernelGenerator
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * ρ z + fderiv ℝ ρ z z

/-- Pointwise scale differentiation of the rescaled kernel, at positive scale. -/
theorem gt836_scaledKernel_scale_derivative
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => gt836_scaledKernel ρ s z) t =
      -(t ^ (d + 1))⁻¹ * gt836_scaleKernelGenerator ρ (t⁻¹ • z) := by
  let u : EuclideanSpace ℝ (Fin d) := t⁻¹ • z
  have hpow : HasDerivAt (fun s : ℝ => s ^ d) ((d : ℝ) * t ^ (d - 1)) t := by
    simpa only [one_mul] using hasDerivAt_pow d t
  have hcoeff := hpow.inv (pow_ne_zero d ht.ne')
  have hinv := hasDerivAt_inv ht.ne'
  have harg := hinv.smul_const z
  have hρcomp : HasDerivAt (fun s : ℝ => ρ (s⁻¹ • z))
      (fderiv ℝ ρ u ((-(t ^ 2)⁻¹) • z)) t := by
    have hρd : DifferentiableAt ℝ ρ u := (hρ.differentiable (by norm_num)) u
    convert (hρd.hasFDerivAt.comp t harg).hasDerivAt using 1 <;>
      simp [Function.comp_def, u]
  have hprod := hcoeff.mul hρcomp
  have hlocal : (fun s => gt836_scaledKernel ρ s z) =ᶠ[𝓝 t]
      (fun s => (s ^ d)⁻¹ * ρ (s⁻¹ • z)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp only [gt836_scaledKernel, abs_of_pos, inv_pos.mpr (pow_pos hs' d)]
  have hprodEq : (fun s : ℝ => (s ^ d)⁻¹ * ρ (s⁻¹ • z)) =ᶠ[𝓝 t]
      ((fun s : ℝ => s ^ d)⁻¹ * (fun s => ρ (s⁻¹ • z))) :=
    Filter.Eventually.of_forall fun s => rfl
  rw [hlocal.deriv_eq, hprodEq.deriv_eq, hprod.deriv]
  have hzu : z = t • u := by
    dsimp [u]
    rw [smul_inv_smul₀ ht.ne']
  rw [hzu]
  simp only [map_smul, smul_eq_mul]
  have hcoef :
      -((d : ℝ) * t ^ (d - 1) / (t ^ d) ^ 2) =
        -(d : ℝ) * (t ^ (d + 1))⁻¹ := by
    by_cases hd : d = 0
    · simp [hd]
    have hpowrel : d - 1 + (d + 1) = d + d := by omega
    field_simp [ht.ne', pow_ne_zero]
    rw [← pow_add, hpowrel]
    rw [pow_add, pow_two]
  have hscale :
      (t ^ d)⁻¹ * (-(t ^ 2)⁻¹) * t = -(t ^ (d + 1))⁻¹ := by
    field_simp [ht.ne', pow_ne_zero]
    rw [pow_succ]
  simp only [inv_smul_smul₀ ht.ne', gt836_scaleKernelGenerator, Pi.inv_apply]
  linear_combination hcoef * ρ u + hscale * fderiv ℝ ρ u u

/-- Joint smoothness of the scaled kernel on positive scales. -/
theorem gt836_scaledKernel_contDiff_joint_positive
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => gt836_scaledKernel ρ p.1 p.2)
      {p | 0 < p.1} := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | 0 < p.1}
  let τ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => p.1
  have hτ : ContDiffOn ℝ ∞ τ S := contDiffOn_fst
  have hτpos : ∀ p ∈ S, 0 < τ p := fun p hp => hp
  have hτne : ∀ p ∈ S, τ p ≠ 0 := fun p hp => (hτpos p hp).ne'
  have hpow : ∀ p ∈ S, (τ p) ^ d ≠ 0 := fun p hp => pow_ne_zero _ (hτne p hp)
  have hfac := ((hτ.pow d).inv hpow).abs
    (fun p hp => inv_ne_zero (hpow p hp))
  have harg := (hτ.inv hτne).smul
    (contDiffOn_snd : ContDiffOn ℝ ∞
      (Prod.snd : (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) S)
  exact hfac.mul (hρ.comp_contDiffOn harg)

/-- The scale-kernel generator is smooth and compactly supported with its base kernel. -/
theorem gt836_scaleKernelGenerator_contDiff_compact
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (gt836_scaleKernelGenerator ρ) ∧
      HasCompactSupport (gt836_scaleKernelGenerator ρ) := by
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun z => fderiv ℝ ρ z z
  have hD : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  have hA : ContDiff ℝ ∞ A := hD.clm_apply contDiff_id
  have hDA : HasCompactSupport A := by
    refine HasCompactSupport.intro (hc.fderiv ℝ) ?_
    intro z hz
    change (fderiv ℝ ρ z) z = 0
    have hzero : fderiv ℝ ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hzero]
    simp
  have hscaled : ContDiff ℝ ∞ (fun z => (d : ℝ) * ρ z) :=
    contDiff_const.mul hρ
  have hscaledC : HasCompactSupport (fun z => (d : ℝ) * ρ z) := by
    change HasCompactSupport ((fun _ : EuclideanSpace ℝ (Fin d) => (d : ℝ)) * ρ)
    exact hc.mul_left
  constructor
  · change ContDiff ℝ ∞ (fun z => (d : ℝ) * ρ z + A z)
    exact hscaled.add hA
  · change HasCompactSupport ((fun z => (d : ℝ) * ρ z) + A)
    exact hscaledC.add hDA

/-- The scale-kernel generator has zero integral, by integrating a compactly supported
coordinate divergence. -/
theorem gt836_scaleKernelGenerator_integral_zero
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) :
    (∫ z, gt836_scaleKernelGenerator ρ z) = 0 := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => PiLp.single 2 i (1 : ℝ)
  let η : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i z => z i * ρ z
  have hηdiff (i : Fin d) : ContDiff ℝ 1 (η i) := by
    have hcoord : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) => z i) := by
      change ContDiff ℝ 1 (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.of_le le_top
    exact hcoord.mul (hρ.of_le (by simp))
  have hηcompact (i : Fin d) : HasCompactSupport (η i) := by
    exact hc.mul_left
  have hηintegral (i : Fin d) :=
    gt836_kernel_derivative_integral (hηdiff i) (hηcompact i)
  have hηderiv (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (η i) z (e i) = ρ z + z i * fderiv ℝ ρ z (e i) := by
    have hρd : DifferentiableAt ℝ ρ z := (hρ.differentiable (by simp)) z
    have hcd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i) z := by
      change DifferentiableAt ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) z
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).hasFDerivAt.differentiableAt
    have hcoordf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => y i) z =
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i := by
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).hasFDerivAt.fderiv
    have hmul := fderiv_mul hcd hρd
    change (fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin d) => y i) * ρ) z) (e i) = _
    rw [hmul]
    rw [hcoordf]
    simp only [add_apply, smul_apply]
    simp [e, PiLp.proj_apply]
    ring
  have hrepr (z : EuclideanSpace ℝ (Fin d)) :
      z = ∑ i, z i • e i := by
    simpa [e] using ((PiLp.basisFun 2 ℝ (Fin d)).sum_repr z).symm
  have hDrepr (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ ρ z z = ∑ i, z i * fderiv ℝ ρ z (e i) := by
    calc
      fderiv ℝ ρ z z = fderiv ℝ ρ z (∑ i, z i • e i) :=
        congrArg (fun v => fderiv ℝ ρ z v) (hrepr z)
      _ = ∑ i, fderiv ℝ ρ z (z i • e i) := map_sum _ _ _
      _ = ∑ i, z i * fderiv ℝ ρ z (e i) := by simp only [map_smul, smul_eq_mul]
  have hpoint (z : EuclideanSpace ℝ (Fin d)) :
      gt836_scaleKernelGenerator ρ z = ∑ i, fderiv ℝ (η i) z (e i) := by
    rw [gt836_scaleKernelGenerator, hDrepr z]
    simp [hηderiv, Finset.sum_add_distrib]
  have htermzero (i : Fin d) :
      (∫ z, fderiv ℝ (η i) z (e i)) = 0 := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (E' := EuclideanSpace ℝ (Fin d)) (e i)
    change (∫ z, ev (fderiv ℝ (η i) z)) = 0
    rw [ev.integral_comp_comm (hηintegral i).1, (hηintegral i).2]
    simp
  have htermintegrable (i : Fin d) :
      Integrable (fun z => fderiv ℝ (η i) z (e i)) := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (E' := EuclideanSpace ℝ (Fin d)) (e i)
    exact ev.integrable_comp (hηintegral i).1
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  rw [integral_finsetSum Finset.univ (fun i hi => htermintegrable i)]
  simp [htermzero]

end PaperFormalization.Internal

end
