module

public import PaperFormalization.Internal.GT836NormalLiftGlobal
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Rescaled kernels and smoothness off the interface -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- The rescaled density corresponding to the fixed averaging kernel. -/
@[expose] noncomputable def gt836_scaledKernel {d : ℕ}
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |(t ^ d)⁻¹| * ρ (t⁻¹ • z)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- Change of variables from fixed averaging coordinates to convolution coordinates. -/
theorem gt836_mollify_eq_scaled_integral
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d) → F)
    {t : ℝ} (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gt836_mollify ρ h t x = ∫ z, gt836_scaledKernel ρ t z • h (x - z) := by
  have hi := Measure.integral_comp_smul volume
    (fun z : EuclideanSpace ℝ (Fin d) => ρ (t⁻¹ • z) • h (x - z)) t
  simp only [inv_smul_smul₀ ht, finrank_euclideanSpace_fin] at hi
  rw [gt836_mollify, hi]
  simp only [gt836_scaledKernel, mul_smul, integral_smul]

/-- The scaled kernel is supported in the ball of radius the absolute scale. -/
theorem gt836_scaledKernel_support
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) {t : ℝ} (ht : t ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) (hz : gt836_scaledKernel ρ t z ≠ 0) :
    ‖z‖ ≤ |t| := by
  have hρz : ρ (t⁻¹ • z) ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hb := hs _ hρz
  calc
    ‖z‖ = ‖t • (t⁻¹ • z)‖ := by rw [smul_inv_smul₀ ht]
    _ = |t| * ‖t⁻¹ • z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
    _ = |t| := mul_one _

omit [CompleteSpace F] in
/-- Joint spatial/scale smoothness off scale zero, using locally uniform compact support. -/
theorem gt836_mollify_contDiff_joint
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (_hc : HasCompactSupport ρ) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → F} (hh : Continuous h) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gt836_mollify ρ h p.2 p.1)
      {p | p.2 ≠ 0} := by
  intro p hp
  let R : ℝ := |p.2| + 1
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {q | q.2 ≠ 0 ∧ |q.2| < R}
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q z => gt836_scaledKernel ρ q.2 z
  have hS : IsOpen S :=
    (isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hpS : p ∈ S := ⟨hp, lt_add_one _⟩
  have hgzero : ∀ q z, q ∈ S → z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
      g q z = 0 := by
    intro q z hq hz
    by_contra hgz
    have hnorm := gt836_scaledKernel_support hs hq.1 z hgz
    exact hz (by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.trans hq.2.le)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (S ×ˢ Set.univ) := by
    let τ : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q => q.1.2
    have hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Set.univ) :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hτne : ∀ q ∈ S ×ˢ Set.univ, τ q ≠ 0 := fun q hq => hq.1.1
    have hpow : ∀ q ∈ S ×ˢ Set.univ, (τ q) ^ d ≠ 0 :=
      fun q hq => pow_ne_zero _ (hτne q hq)
    have hfac := ((hτ.pow d).inv hpow).abs (fun q hq => inv_ne_zero (hpow q hq))
    have harg := (hτ.inv hτne).smul (contDiffOn_snd : ContDiffOn ℝ ∞
      (Prod.snd : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d)) (S ×ˢ Set.univ))
    exact hfac.mul (hρ.comp_contDiffOn harg)
  have hconv := contDiffOn_convolution_left_with_param_comp
    (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) contDiffOn_fst hS
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) hgzero hh.locallyIntegrable hg
  have hlocal : ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ => gt836_mollify ρ h q.2 q.1) S := by
    apply hconv.congr
    intro q hq
    exact gt836_mollify_eq_scaled_integral ρ h hq.1 q.1
  exact (hlocal.contDiffAt (hS.mem_nhds hpS)).contDiffWithinAt

omit [CompleteSpace F] in
/-- The concrete normal-jet construction is smooth away from the interface. -/
theorem gt836_normalJet_contDiff_off_plane
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → F} (hh : Continuous h) :
    ContDiffOn ℝ ∞ (gt836_normalJet ρ h) {p | p.2 ≠ 0} := by
  have harg : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (p.1, |p.2|)) {p | p.2 ≠ 0} :=
    contDiffOn_fst.prodMk (contDiffOn_snd.abs (fun _ hp => hp))
  have hcomp := (gt836_mollify_contDiff_joint hρ hc hs hh).comp harg
    (fun p hp => abs_ne_zero.mpr hp)
  exact contDiffOn_snd.smul hcomp

/-- Boundary differentiability and off-plane smoothness give differentiability everywhere. -/
theorem gt836_normalJet_differentiable
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : HolderWith K β h) : Differentiable ℝ (gt836_normalJet ρ h) := by
  intro p
  by_cases hp : p.2 = 0
  · have heq : p = (p.1, 0) := Prod.ext rfl hp
    rw [heq]
    exact (gt836_normalJet_hasFDerivAt hρ.continuous hc hn hs hm hβ hh p.1).differentiableAt
  · have hd := (gt836_normalJet_contDiff_off_plane hρ hc hs
      (hh.continuous hβ)).differentiableOn (by simp)
    exact (hd p hp).differentiableAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp)

/-- The ambient lift has genuine ambient derivatives, including at the plane. -/
theorem gt836_globalNormalLift_differentiable
    {n : ℕ} (j : Fin n) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : HolderWith K β h) : Differentiable ℝ (gt836_globalNormalLift j ρ h) := by
  let Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (gt836_normalProjection n j).prod (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j)
  change Differentiable ℝ ((gt836_normalJet ρ h) ∘ Q)
  exact (gt836_normalJet_differentiable hρ hc hn hs hm hβ hh).comp Q.differentiable

end PaperFormalization.Internal

end
