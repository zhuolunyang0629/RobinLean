module

public import PaperFormalization.Internal.GT836FlatEquationGeometry
public import PaperFormalization.Internal.GT836FlatEquationAlgebra
public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Outer Dirichlet estimate, Step 2: transfer of the interior weak equation through the chart

`coeffA Ψ χ = |det DΨ| (Dχ ∘ Ψ)(Dχ ∘ Ψ)ᵀ` (the matrix of the flat conormal equation). A `C¹` test `φ` compactly supported in `Y` is
pushed to `1_D · (φ ∘ χ)` (`D = U₀ ∩ χ⁻¹ Y = Ψ(Y)`), the interior identity `∫_W ⟨g, ∇ψ⟩ = 0` is applied, and
the change of variables `x = Ψ z` gives `∫_Y Σᵢ Σₖ A_ik (DΨᵀ g ∘ Ψ)_k ∂ᵢφ = 0`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11


/-- The transformed coefficient matrix `A = |det DΨ| · (Dχ ∘ Ψ)(Dχ ∘ Ψ)ᵀ` (as in the flat conormal equation). -/
noncomputable def coeffA {n : ℕ} (Ψ χ : E n → E n) (i k : Fin n) (z : E n) : ℝ :=
  |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| *
    ∑ l : Fin n, ((fderiv ℝ χ (Ψ z)) (PiLp.single 2 l (1 : ℝ))) i *
      ((fderiv ℝ χ (Ψ z)) (PiLp.single 2 l (1 : ℝ))) k

/-- `DΨ(y) ∘ Dχ(Ψ y) = id` from `Ψ ∘ χ = id` on an open set containing `Ψ(Y)`. -/
theorem fderiv_comp_inv_of_open {n : ℕ} {Y D : Set (E n)} {Ψ χ : E n → E n}
    (hYo : IsOpen Y) (hDo : IsOpen D)
    (hΨ : ContDiffOn ℝ 1 Ψ Y) (hχ : ContDiffOn ℝ 1 χ D) (hΨD : Set.MapsTo Ψ Y D)
    (hχΨ : ∀ y ∈ Y, χ (Ψ y) = y) (hΨχ : ∀ x ∈ D, Ψ (χ x) = x) {y : E n} (hy : y ∈ Y) :
    (fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y)) = ContinuousLinearMap.id ℝ (E n) := by
  have hx : Ψ y ∈ D := hΨD hy
  have hΨd : DifferentiableAt ℝ Ψ y :=
    (hΨ.contDiffAt (hYo.mem_nhds hy)).differentiableAt one_ne_zero
  have hχd : DifferentiableAt ℝ χ (Ψ y) :=
    (hχ.contDiffAt (hDo.mem_nhds hx)).differentiableAt one_ne_zero
  have hg : HasFDerivAt Ψ (fderiv ℝ Ψ y) (χ (Ψ y)) := by
    rw [hχΨ y hy]
    exact hΨd.hasFDerivAt
  have h1 : HasFDerivAt (Ψ ∘ χ) ((fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y))) (Ψ y) :=
    hg.comp (Ψ y) hχd.hasFDerivAt
  have heq : Ψ ∘ χ =ᶠ[𝓝 (Ψ y)] id :=
    Filter.eventuallyEq_of_mem (hDo.mem_nhds hx) (fun z hz => hΨχ z hz)
  have h2 : HasFDerivAt (Ψ ∘ χ) (ContinuousLinearMap.id ℝ (E n)) (Ψ y) :=
    (hasFDerivAt_id (Ψ y)).congr_of_eventuallyEq heq
  exact h1.unique h2

/-- Support facts for the pushed test `1_D · (φ ∘ χ)` with `D ⊇ Ψ(Y)`. -/
theorem push_tsupport_of_open {n : ℕ} {Y D : Set (E n)} {Ψ χ : E n → E n}
    (hΨc : ContinuousOn Ψ Y) (hΨD : Set.MapsTo Ψ Y D) (hΨχ : ∀ x ∈ D, Ψ (χ x) = x)
    {φ : E n → ℝ} (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Y) :
    IsCompact (Ψ '' tsupport φ) ∧ Ψ '' tsupport φ ⊆ D ∧
      tsupport (D.indicator (φ ∘ χ)) ⊆ Ψ '' tsupport φ := by
  have hK : IsCompact (Ψ '' tsupport φ) := hφc.image_of_continuousOn (hΨc.mono hφs)
  refine ⟨hK, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hΨD (hφs hy)
  · apply closure_minimal _ hK.isClosed
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD] at hx
      exact ⟨χ x, subset_tsupport _ hx, hΨχ x hxD⟩
    · exact absurd (Set.indicator_of_notMem hxD _) hx

/-- Step 2 (abstract): transfer of an interior weak identity `∫_W ⟨g, ∇ψ⟩ = 0` (tests supported in
`W ∩ G`) through a `C¹` chart `Ψ : Y → W ∩ G` with `C¹` inverse `χ` on an open `U₀ ⊇ Ψ(Y)`: for every
`C¹` test `φ` compactly supported in `Y`,
`∫_Y Σᵢ Σₖ A_ik (DΨᵀ g ∘ Ψ)_k ∂ᵢφ = 0` with `A = coeffA Ψ χ`. -/
theorem weak_transfer {n : ℕ} (W Y : TopologicalSpace.Opens (E n)) (Ψ χ : E n → E n)
    (U₀ : Set (E n)) (hU₀ : IsOpen U₀) (hΨC : ContDiffOn ℝ 1 Ψ (Y : Set (E n)))
    (hχC : ContDiffOn ℝ 1 χ U₀) (hΨU : Set.MapsTo Ψ (Y : Set (E n)) U₀)
    (hχΨ : ∀ z ∈ (Y : Set (E n)), χ (Ψ z) = z) (hΨχ : ∀ x ∈ U₀, Ψ (χ x) = x)
    (G : Set (E n)) (hΨG : Set.MapsTo Ψ (Y : Set (E n)) ((W : Set (E n)) ∩ G))
    (g : E n → E n)
    (hweak : ∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (E n)) ∩ G →
      (∫ x, inner ℝ (g x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) = 0)
    (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (Y : Set (E n))) :
    (∫ z, (∑ i, ∑ k, coeffA Ψ χ i k z *
      (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (g (Ψ z))) k *
        (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Y : Set (E n))) = 0 := by
  set D : Set (E n) := U₀ ∩ χ ⁻¹' (Y : Set (E n)) with hDdef
  have hDo : IsOpen D := hχC.continuousOn.isOpen_inter_preimage hU₀ Y.isOpen
  have hDU : D ⊆ U₀ := Set.inter_subset_left
  have hΨD : Set.MapsTo Ψ (Y : Set (E n)) D := fun z hz => ⟨hΨU hz, by
    rw [Set.mem_preimage, hχΨ z hz]; exact hz⟩
  have hΨχD : ∀ x ∈ D, Ψ (χ x) = x := fun x hx => hΨχ x hx.1
  have hDimg : Ψ '' (Y : Set (E n)) = D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩; exact hΨD hz
    · intro x hx; exact ⟨χ x, hx.2, hΨχD x hx⟩
  have hDW : D ⊆ (W : Set (E n)) ∩ G := by
    intro x hx
    rw [← hΨχD x hx]
    exact hΨG hx.2
  have hpush := push_tsupport_of_open hΨC.continuousOn hΨD hΨχD hφc hφs
  have htsD : tsupport (D.indicator (φ ∘ χ)) ⊆ D := hpush.2.2.trans hpush.2.1
  have hψ1 : ContDiff ℝ 1 (D.indicator (φ ∘ χ)) :=
    gt836_v04b_push_contDiff hDo (hχC.mono hDU) hφ htsD
  have hψc : HasCompactSupport (D.indicator (φ ∘ χ)) :=
    hpush.1.of_isClosed_subset (isClosed_tsupport _) hpush.2.2
  have key := hweak _ hψ1 hψc (htsD.trans hDW)
  have hL1 : (∫ x, inner ℝ (g x) (gradient (D.indicator (φ ∘ χ)) x)
        ∂volume.restrict (W : Set (E n))) =
      ∫ x in Ψ '' (Y : Set (E n)), inner ℝ (g x) (gradient (D.indicator (φ ∘ χ)) x) := by
    rw [hDimg]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet
      (fun x hx => (hDW hx).1) ?_
    intro x hx
    have hx' : x ∉ tsupport (D.indicator (φ ∘ χ)) := fun h => hx.2 (htsD h)
    simp [gradient, fderiv_of_notMem_tsupport ℝ hx']
  have hΨdiff : ∀ y ∈ (Y : Set (E n)), HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) (Y : Set (E n)) y :=
    fun y hy => ((hΨC.contDiffAt (Y.isOpen.mem_nhds hy)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn Ψ (Y : Set (E n)) := fun z₁ h₁ z₂ h₂ h => by
    rw [← hχΨ z₁ h₁, ← hχΨ z₂ h₂, h]
  have hL2 := integral_image_eq_integral_abs_det_fderiv_smul volume Y.isOpen.measurableSet
    hΨdiff hinj (fun x => inner ℝ (g x) (gradient (D.indicator (φ ∘ χ)) x))
  have hL3 : (∫ y in (Y : Set (E n)), |(fderiv ℝ Ψ y).det| •
        inner ℝ (g (Ψ y)) (gradient (D.indicator (φ ∘ χ)) (Ψ y))) =
      ∫ z, (∑ i, ∑ k, coeffA Ψ χ i k z *
        (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (g (Ψ z))) k *
          (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (Y : Set (E n)) := by
    refine setIntegral_congr_fun Y.isOpen.measurableSet (fun y hy => ?_)
    have hgrad : gradient (D.indicator (φ ∘ χ)) (Ψ y) =
        (InnerProductSpace.toDual ℝ (E n)).symm ((fderiv ℝ φ y).comp (fderiv ℝ χ (Ψ y))) := by
      have h := gt836_v04b_push_hasFDerivAt hDo (hχC.mono hDU) hφ (hΨD hy)
      rw [hχΨ y hy] at h
      rw [gradient, h.fderiv]
    rw [hgrad, real_inner_comm, InnerProductSpace.toDual_symm_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    exact gt836_v04b_integrand_eq (fderiv ℝ χ (Ψ y)) (fderiv ℝ Ψ y)
      (fderiv_comp_inv_of_open Y.isOpen hDo hΨC (hχC.mono hDU) hΨD hχΨ hΨχD hy) (fderiv ℝ φ y)
      (g (Ψ y)) _
  exact hL3.symm.trans (hL2.symm.trans (hL1.symm.trans key))

end PaperFormalization.Internal.GT836V11

end
