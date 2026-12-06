module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.GT836TraceChartMeasure

/-! # Outer Dirichlet estimate, helpers: `H¹` pullback through a chart and transport of surface-a.e. identities -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators RealInnerProductSpace

namespace PaperFormalization.Internal.GT836V11

open PaperFormalization.Sobolev

/-- Pullback of an `H¹(W)` element through a `C¹` map `Ψ : Y → W` with a `C¹` inverse `χ` defined on an
open set `U₀ ⊇ Ψ(Y)` (both derivatives bounded by `L`): an `H¹(Y)` element with the adjoint weak
gradient. -/
theorem pullback_h1 {n : ℕ} (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (U₀ : Set (EuclideanSpace ℝ (Fin n)))
    (hU₀ : IsOpen U₀) (hΨU : Set.MapsTo Ψ (Y : Set (EuclideanSpace ℝ (Fin n))) U₀)
    (hΨW : Set.MapsTo Ψ (Y : Set (EuclideanSpace ℝ (Fin n))) (W : Set (EuclideanSpace ℝ (Fin n))))
    (hχΨ : ∀ z ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), χ (Ψ z) = z)
    (hΨχ : ∀ x ∈ U₀, Ψ (χ x) = x)
    (hΨC : ContDiffOn ℝ 1 Ψ (Y : Set (EuclideanSpace ℝ (Fin n)))) (hχC : ContDiffOn ℝ 1 χ U₀)
    (L : ℝ) (hΨL : ∀ z ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ z‖ ≤ L)
    (hχL : ∀ x ∈ U₀, ‖fderiv ℝ χ x‖ ≤ L) (u : ↥(h1_subspace W)) :
    ∃ U : ↥(h1_subspace Y),
      (U.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))]
        (fun z => (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (Ψ z)) ∧
      (U.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))]
        (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ z))
          ((u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ z))) := by
  let W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨U₀ ∩ χ ⁻¹' (Y : Set (EuclideanSpace ℝ (Fin n))), hχC.continuousOn.isOpen_inter_preimage hU₀ Y.isOpen⟩
  have hW'W : W' ≤ W := by
    intro x hx
    obtain ⟨hxU, hxY⟩ := hx
    rw [← hΨχ x hxU]
    exact hΨW hxY
  have hfg : has_weak_gradient_on W' (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)
      (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    has_weak_gradient_on_mono u.2 hW'W
  have hmono : volume.restrict (W' : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) := Measure.restrict_mono hW'W le_rfl
  have hf : MemLp (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (W' : Set (EuclideanSpace ℝ (Fin n)))) := (Lp.memLp u.val.fst).mono_measure hmono
  have hg : MemLp (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (W' : Set (EuclideanSpace ℝ (Fin n)))) := (Lp.memLp u.val.snd).mono_measure hmono
  obtain ⟨h1, h2, hw⟩ := has_weak_gradient_on_comp_diffeo W' Y Ψ χ
    (fun z hz => ⟨hΨU hz, by rw [Set.mem_preimage, hχΨ z hz]; exact hz⟩)
    (fun x hx => hx.2) hχΨ (fun x hx => hΨχ x hx.1) hΨC (hχC.mono fun x hx => hx.1) L hΨL
    (fun x hx => hχL x hx.1) _ _ hf hg hfg
  refine ⟨⟨WithLp.toLp 2 (h1.toLp _, h2.toLp _), ?_⟩, h1.coeFn_toLp, h2.coeFn_toLp⟩
  change has_weak_gradient_on Y (h1.toLp _) (h2.toLp _)
  exact (has_weak_gradient_on_congr_ae h1.coeFn_toLp h2.coeFn_toLp).mpr hw


/-- Surface-a.e. identities transport through a continuous map with a Lipschitz left inverse
(surface null sets are pulled back to null sets). -/
theorem ae_comp_of_lipschitz_inv {n : ℕ} (d : ℕ) {S R : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) {Φ Φinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContinuousOn Φ S) (hmaps : Set.MapsTo Φ S R) (hleft : ∀ x ∈ S, Φinv (Φ x) = x)
    {K : ℝ≥0} (hK : LipschitzOnWith K Φinv (Φ '' S)) {g g' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : g =ᵐ[(Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin n))).restrict R] g') :
    (fun x => g (Φ x)) =ᵐ[(Measure.euclideanHausdorffMeasure d :
      Measure (EuclideanSpace ℝ (Fin n))).restrict S] (fun x => g' (Φ x)) := by
  have hΦm : AEMeasurable Φ ((Measure.euclideanHausdorffMeasure d :
      Measure (EuclideanSpace ℝ (Fin n))).restrict S) := hΦ.aemeasurable hS
  have hmap := GT836TraceChart.map_restrict_le d hS hΦm hmaps hleft hK
  exact ae_eq_comp' hΦm h
    ((Measure.absolutelyContinuous_of_le hmap).trans Measure.smul_absolutelyContinuous)

end PaperFormalization.Internal.GT836V11

end
