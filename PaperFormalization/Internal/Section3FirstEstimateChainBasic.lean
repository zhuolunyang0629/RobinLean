module

public import PaperFormalization.Internal.Section3LocalChartBlock
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Set

/-! # Section 3 first estimate: inverse chart derivatives, null sets, the vertical affine correction

Derivatives of mutually inverse C¹ maps, transfer of a.e. equality through the inverse chart, and the
constant derivative of the vertical affine correction. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section Chain

variable {n : ℕ}

/-- Derivatives of mutually inverse C¹ maps between open sets are mutually inverse. -/
theorem section3_first_estimate_inv_fderiv
    {Ψ Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P N₂ : Set (EuclideanSpace ℝ (Fin n))} (hP : IsOpen P) (hN₂ : IsOpen N₂)
    (hΨd : DifferentiableOn ℝ Ψ P) (hΨid : DifferentiableOn ℝ Ψi N₂)
    (hmaps : ∀ x ∈ N₂, Ψi x ∈ P) (hmapsΨ : ∀ z ∈ P, Ψ z ∈ N₂)
    (hleft : ∀ z ∈ P, Ψi (Ψ z) = z) (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N₂) :
    (∀ v, fderiv ℝ Ψ (Ψi x) (fderiv ℝ Ψi x v) = v) ∧
      ∀ v, fderiv ℝ Ψi x (fderiv ℝ Ψ (Ψi x) v) = v := by
  have hz : Ψi x ∈ P := hmaps x hx
  have hdΨ : DifferentiableAt ℝ Ψ (Ψi x) := hΨd.differentiableAt (hP.mem_nhds hz)
  have hdΨi : DifferentiableAt ℝ Ψi x := hΨid.differentiableAt (hN₂.mem_nhds hx)
  have h1 : fderiv ℝ (Ψ ∘ Ψi) x = ContinuousLinearMap.id ℝ _ := by
    have heq : Ψ ∘ Ψi =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hN₂.mem_nhds hx) fun y hy => hright y hy
    rw [heq.fderiv_eq, fderiv_id]
  have h2 : fderiv ℝ (Ψi ∘ Ψ) (Ψi x) = ContinuousLinearMap.id ℝ _ := by
    have heq : Ψi ∘ Ψ =ᶠ[𝓝 (Ψi x)] id :=
      Filter.eventually_of_mem (hP.mem_nhds hz) fun y hy => hleft y hy
    rw [heq.fderiv_eq, fderiv_id]
  rw [fderiv_comp x hdΨ hdΨi] at h1
  have hdΨi' : DifferentiableAt ℝ Ψi (Ψ (Ψi x)) := by rwa [hright x hx]
  rw [fderiv_comp (Ψi x) hdΨi' hdΨ, hright x hx] at h2
  constructor
  · intro v
    have := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v) h1
    simpa using this
  · intro v
    have := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v) h2
    simpa using this

/-- The image of a null set under the C¹ chart is null: a.e. equality transfers through `Ψi`. -/
theorem section3_first_estimate_ae_comp
    {P N₂ : Set (EuclideanSpace ℝ (Fin n))} (hP : MeasurableSet P) (hN₂ : MeasurableSet N₂)
    {Ψ Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨd : DifferentiableOn ℝ Ψ P) (hmaps : ∀ x ∈ N₂, Ψi x ∈ P)
    (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x) {wt f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwt : wt =ᵐ[volume.restrict P] fun z => f (Ψ z)) :
    (fun x => wt (Ψi x)) =ᵐ[volume.restrict N₂] f := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := {z | z ∈ P ∧ wt z ≠ f (Ψ z)} with hBdef
  have hB : volume B = 0 := by
    have h1 := (ae_restrict_iff' hP).1 hwt
    rw [ae_iff] at h1
    refine measure_mono_null (fun z hz => ?_) h1
    simp only [Set.mem_setOf_eq, Classical.not_imp]
    exact hz
  have hΨB : volume (Ψ '' B) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hΨd.mono fun z hz => hz.1) hB
  have h1 : ∀ᵐ x ∂volume.restrict N₂, x ∉ Ψ '' B :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hΨB)
  filter_upwards [h1, ae_restrict_mem hN₂] with x hx1 hx2
  by_contra hne
  apply hx1
  refine ⟨Ψi x, ⟨hmaps x hx2, ?_⟩, hright x hx2⟩
  rwa [hright x hx2]

/-- Hypothesis-form of the inverse-derivative identities (proved in `Section3FirstEstimateChainBasic`). -/
theorem section3_first_estimate_inv_fderiv_sub
    {A B Fx Fy : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAF : ∀ v, A (Fx v) = v) (hFB : ∀ v, Fy (B v) = v) :
    ‖A - B‖ ≤ ‖A‖ * (‖Fy - Fx‖ * ‖B‖) := by
  have hid : A - B = A.comp ((Fy - Fx).comp B) := by
    ext1 v
    simp [hAF, hFB, map_sub]
  rw [hid]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- `d ≤ r^{1-β} d^β` for `0 ≤ d ≤ r`. -/
theorem section3_first_estimate_le_rpow {β d r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 ≤ d)
    (hdr : d ≤ r) : d ≤ r ^ (1 - β) * d ^ β := by
  have h1 : d = d ^ (1 - β) * d ^ β := by
    rw [← Real.rpow_add' hd (by rw [sub_add_cancel]; exact one_ne_zero), sub_add_cancel,
      Real.rpow_one]
  have h2 : d ^ (1 - β) ≤ r ^ (1 - β) := Real.rpow_le_rpow hd hdr (by linarith)
  calc d = d ^ (1 - β) * d ^ β := h1
    _ ≤ r ^ (1 - β) * d ^ β := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd _)

/-- The vertical affine correction `ℓ x = B₀ + A₀ (Q (x - a))ₙ`: C¹ with a constant derivative of
norm `≤ |A₀|`. -/
theorem section3_first_estimate_vertical_affine
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (B₀ A₀ : ℝ) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hℓx : ∀ x, ℓ x = B₀ + A₀ * (Q (x - a)).snd) :
    ∃ L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ‖L₀‖ ≤ |A₀| ∧ (∀ x, HasFDerivAt ℓ L₀ x) ∧
      ContDiff ℝ 1 ℓ := by
  let Ls : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hLs : ∀ y, Ls y = (Q y).snd := fun y => rfl
  have hLsn : ‖Ls‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [hLs, one_mul, Real.norm_eq_abs]
    exact (section3LocalChart_chart_norm_le Q y).2
  have hfun : ℓ = fun x => B₀ + A₀ * Ls (x - a) := by
    funext x
    rw [hℓx, hLs]
  refine ⟨A₀ • Ls, ?_, ?_, ?_⟩
  · calc ‖A₀ • Ls‖ ≤ ‖A₀‖ * ‖Ls‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ |A₀| * 1 := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hLsn (abs_nonneg _)
      _ = |A₀| := mul_one _
  · intro x
    rw [hfun]
    have h1 : HasFDerivAt (fun y => Ls (y - a)) Ls x := by
      have := Ls.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact (h1.const_mul A₀).const_add B₀
  · rw [hfun]
    exact contDiff_const.add (contDiff_const.mul (Ls.contDiff.comp (contDiff_id.sub contDiff_const)))

end Chain

end PaperFormalization.Internal

end
