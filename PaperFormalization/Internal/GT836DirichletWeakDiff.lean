module

public import PaperFormalization.Internal.GT836DirichletWeak
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The conormal identity for `U − Eh`

Integrability of the flux functional, the subtraction step `V = D0 − DE ⇒ f_i = −Σₖ A_ik DE_k`, continuity of
`coeffA` and the difference form `weak_eq_diff` for `U − Eh`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11


/-- The conormal flux functional `z ↦ Σᵢ Σₖ A_ik w_k ∂ᵢφ` is integrable on a bounded open set for
`w ∈ L²`, `A` continuous on the closure and `φ` a `C¹` compactly supported test. -/
theorem flux_integrable {n : ℕ} (Y : TopologicalSpace.Opens (E n))
    (hYb : Bornology.IsBounded (Y : Set (E n)))
    (A : Fin n → Fin n → E n → ℝ) (hAc : ∀ i k, ContinuousOn (A i k) (closure (Y : Set (E n))))
    (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (w : E n → E n) (hw : MemLp w 2 (volume.restrict (Y : Set (E n)))) :
    Integrable (fun z => ∑ i, ∑ k, A i k z * w z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
      (volume.restrict (Y : Set (E n))) := by
  have : IsFiniteMeasure (volume.restrict (Y : Set (E n))) :=
    isFiniteMeasure_restrict.2 hYb.measure_lt_top.ne
  have hYm : MeasurableSet (Y : Set (E n)) := Y.isOpen.measurableSet
  have hw1 : Integrable w (volume.restrict (Y : Set (E n))) := hw.integrable (by norm_num)
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨Cφ, hCφ⟩ := hDφ.bounded_above_of_compact_support (hφc.fderiv ℝ)
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  obtain ⟨CA, hCA⟩ := hYb.isCompact_closure.exists_bound_of_continuousOn (hAc i k)
  have hwk : Integrable (fun z => w z k) (volume.restrict (Y : Set (E n))) :=
    (EuclideanSpace.proj k : E n →L[ℝ] ℝ).integrable_comp hw1
  have hm : AEStronglyMeasurable (fun z => A i k z * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
      (volume.restrict (Y : Set (E n))) :=
    (((hAc i k).mono subset_closure).mul
      (hDφ.clm_apply continuous_const).continuousOn).aestronglyMeasurable hYm
  have hbd : ∀ᵐ z ∂(volume.restrict (Y : Set (E n))),
      ‖A i k z * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))‖ ≤ CA * (Cφ * 1) := by
    refine ae_restrict_of_forall_mem hYm fun z hz => ?_
    rw [norm_mul]
    refine mul_le_mul (hCA z (subset_closure hz)) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hCA z (subset_closure hz)))
    refine ((fderiv ℝ φ z).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one]
    exact mul_le_mul_of_nonneg_right (hCφ z) zero_le_one
  have h := hwk.bdd_mul hm hbd
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only
  ring

/-- Subtraction form: if `D0` satisfies the homogeneous conormal identity on `Y` and
`V.snd = D0 − DE` a.e., then `V` satisfies the identity with data `f_i = −Σₖ A_ik DE_k`. -/
theorem weak_eq_sub {n : ℕ} (Y : TopologicalSpace.Opens (E n))
    (hYb : Bornology.IsBounded (Y : Set (E n)))
    (A : Fin n → Fin n → E n → ℝ) (hAc : ∀ i k, ContinuousOn (A i k) (closure (Y : Set (E n))))
    (D0 DE Dv : E n → E n)
    (hD0 : MemLp D0 2 (volume.restrict (Y : Set (E n))))
    (hDE : MemLp DE 2 (volume.restrict (Y : Set (E n))))
    (hDv : Dv =ᵐ[volume.restrict (Y : Set (E n))] fun z => D0 z - DE z)
    (hw0 : ∀ φ : E n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ (Y : Set (E n)) →
      (∫ z, (∑ i, ∑ k, A i k z * D0 z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Y : Set (E n))) = 0)
    (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (Y : Set (E n))) :
    (∫ z, (∑ i, ∑ k, A i k z * Dv z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Y : Set (E n))) =
      ∫ z, (∑ i, (-∑ k, A i k z * DE z k) * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Y : Set (E n)) := by
  have hI0 := flux_integrable Y hYb A hAc φ hφ hφc D0 hD0
  have hIE := flux_integrable Y hYb A hAc φ hφ hφc DE hDE
  have h1 : (∫ z, (∑ i, ∑ k, A i k z * Dv z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
        ∂volume.restrict (Y : Set (E n))) =
      ∫ z, ((∑ i, ∑ k, A i k z * D0 z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) -
        (∑ i, ∑ k, A i k z * DE z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))))
        ∂volume.restrict (Y : Set (E n)) := by
    refine integral_congr_ae ?_
    filter_upwards [hDv] with z hz
    rw [hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.sub_apply]
    ring
  rw [h1, integral_sub hI0 hIE, hw0 φ hφ hφc hφs, zero_sub, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]


/-- The coefficients `coeffA Ψ χ` are continuous on an open set `O` on which `Ψ` is `C¹` and which
`Ψ` maps into the open domain `U₀` of the `C¹` inverse `χ`. -/
theorem coeffA_continuousOn {n : ℕ} {Ψ χ : E n → E n} {O U₀ : Set (E n)} (hO : IsOpen O)
    (hU₀ : IsOpen U₀) (hΨC : ContDiffOn ℝ 1 Ψ O) (hχC : ContDiffOn ℝ 1 χ U₀)
    (hΨU : Set.MapsTo Ψ O U₀) (i k : Fin n) :
    ContinuousOn (coeffA Ψ χ i k) O := by
  have hDΨ : ContinuousOn (fun z => fderiv ℝ Ψ z) O := hΨC.continuousOn_fderiv_of_isOpen hO le_rfl
  have hDχ : ContinuousOn (fun z => fderiv ℝ χ (Ψ z)) O :=
    (hχC.continuousOn_fderiv_of_isOpen hU₀ le_rfl).comp hΨC.continuousOn hΨU
  have hdet : ContinuousOn (fun z => |LinearMap.det (fderiv ℝ Ψ z).toLinearMap|) O :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hDΨ).abs
  have hcoord (m : Fin n) (l : Fin n) :
      ContinuousOn (fun z => ((fderiv ℝ χ (Ψ z)) (PiLp.single 2 l (1 : ℝ))) m) O :=
    (PiLp.continuous_apply 2 _ m).comp_continuousOn (hDχ.clm_apply continuousOn_const)
  unfold coeffA
  exact hdet.mul (continuousOn_finsetSum _ fun l _ => (hcoord i l).mul (hcoord k l))

/-- Difference form: for `V = U − Eh` with `U` the pullback of a weak solution `u` of the
interior equation on `W ∩ G` and `Eh` the realization of a `C¹` lift `Ê`, the conormal identity on
`Y` holds with `A = coeffA Ψ χ` and data `f_i = −Σₖ A_ik (∇Ê)_k`. -/
theorem weak_eq_diff {n : ℕ} (W Y : TopologicalSpace.Opens (E n))
    (hYb : Bornology.IsBounded (Y : Set (E n))) (Ψ χ : E n → E n) (O U₀ : Set (E n))
    (hO : IsOpen O) (hU₀ : IsOpen U₀) (hclO : closure (Y : Set (E n)) ⊆ O)
    (hΨC : ContDiffOn ℝ 1 Ψ O) (hχC : ContDiffOn ℝ 1 χ U₀) (hΨU : Set.MapsTo Ψ O U₀)
    (hχΨ : ∀ z ∈ (Y : Set (E n)), χ (Ψ z) = z) (hΨχ : ∀ x ∈ U₀, Ψ (χ x) = x)
    (G : Set (E n)) (hΨG : Set.MapsTo Ψ (Y : Set (E n)) ((W : Set (E n)) ∩ G))
    (u : ↥(Sobolev.h1_subspace W))
    (hweak : ∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (E n)) ∩ G →
      (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) = 0)
    (U Eh : ↥(Sobolev.h1_subspace Y))
    (hU2 : (U.val.snd : E n → E n) =ᵐ[volume.restrict (Y : Set (E n))]
      (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z))
        ((u.val.snd : E n → E n) (Ψ z))))
    (Ê : E n → ℝ)
    (hEh2 : (Eh.val.snd : E n → E n) =ᵐ[volume.restrict (Y : Set (E n))] gradient Ê)
    (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (Y : Set (E n))) :
    (∫ z, (∑ i, ∑ k, coeffA Ψ χ i k z * ((U - Eh : ↥(Sobolev.h1_subspace Y)).val.snd : E n → E n) z k *
        (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Y : Set (E n))) =
      ∫ z, (∑ i, (-∑ k, coeffA Ψ χ i k z * gradient Ê z k) *
        (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Y : Set (E n)) := by
  have hYO : (Y : Set (E n)) ⊆ O := subset_closure.trans hclO
  have hAc : ∀ i k, ContinuousOn (coeffA Ψ χ i k) (closure (Y : Set (E n))) :=
    fun i k => (coeffA_continuousOn hO hU₀ hΨC hχC hΨU i k).mono hclO
  have hD0 : MemLp (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z))
      ((u.val.snd : E n → E n) (Ψ z))) 2 (volume.restrict (Y : Set (E n))) :=
    (Lp.memLp U.val.snd).ae_eq hU2
  have hDE : MemLp (gradient Ê) 2 (volume.restrict (Y : Set (E n))) :=
    (Lp.memLp Eh.val.snd).ae_eq hEh2
  have hsub : ((U - Eh : ↥(Sobolev.h1_subspace Y)).val.snd : E n → E n) =ᵐ[
      volume.restrict (Y : Set (E n))]
      (U.val.snd : E n → E n) - (Eh.val.snd : E n → E n) := by
    have e : (U - Eh : ↥(Sobolev.h1_subspace Y)).val.snd = U.val.snd - Eh.val.snd := rfl
    rw [e]
    exact Lp.coeFn_sub _ _
  have hDv : ((U - Eh : ↥(Sobolev.h1_subspace Y)).val.snd : E n → E n) =ᵐ[
      volume.restrict (Y : Set (E n))]
      fun z => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z)) ((u.val.snd : E n → E n) (Ψ z)) -
        gradient Ê z := by
    filter_upwards [hsub, hU2, hEh2] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  exact weak_eq_sub Y hYb (coeffA Ψ χ) hAc _ _ _ hD0 hDE hDv
    (fun ψ hψ hψc hψs => weak_transfer W Y Ψ χ U₀ hU₀ (hΨC.mono hYO) hχC
      (fun z hz => hΨU (hYO hz)) hχΨ hΨχ G hΨG (u.val.snd : E n → E n) hweak ψ hψ hψc hψs)
    φ hφ hφc hφs

end PaperFormalization.Internal.GT836V11

end
