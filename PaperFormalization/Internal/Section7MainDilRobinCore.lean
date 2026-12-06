module

public import PaperFormalization.Internal.Section7MainDilRobinTransport
public import PaperFormalization.Internal.Section7MainDilRobinIdentity

/-! # DIL-A2, core: the dilated phases solve the dilated Robin weak form

Phase-wise form of DIL-A2: from the three clauses of the frozen weak form for `(u⁺, u⁻)` on `(U, V)` at
bonding `γ`, the dilated phases `(u′⁺, u′⁻) = μ (u⁺, u⁻)(·/μ)` (DIL-A1 via `section7_dilrobin_push`) satisfy
the three clauses on `(μU, μV)` at bonding `μγ` (test functions pulled back by `section7_dilrobin_pull`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- Datum clause under the dilation. -/
theorem section7_dilrobin_datum_clause {n : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (Ω Ω' FU : Set (EuclideanSpace ℝ (Fin n))) (hΩ' : Ω' = (fun x => μ • x) '' Ω)
    (hΩU : frontier Ω ⊆ FU) (t t' φ φ' : EuclideanSpace ℝ (Fin n) → ℝ)
    (ht : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict FU, t' (μ • x) = μ * t x)
    (h1 : t =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω)] φ)
    (hφ : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω), φ' (μ • x) = μ * φ x) :
    t' =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω')] φ' := by
  refine section7_dilrobin_hausdorff_ae_push n (n - 1) μ hμ (frontier Ω')
    (p := fun y => t' y = φ' y) ?_
  rw [section7_dilrobin_preimage_frontier μ hμ Ω Ω' hΩ']
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩU ht, h1, hφ] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

/-- Zero outer trace pulls back under the dilation. -/
theorem section7_dilrobin_zero_transfer {n : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (Ω Ω' FU : Set (EuclideanSpace ℝ (Fin n))) (hΩ' : Ω' = (fun x => μ • x) '' Ω)
    (hΩU : frontier Ω ⊆ FU) (t t' : EuclideanSpace ℝ (Fin n) → ℝ)
    (ht : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict FU, t' (μ • x) = t x)
    (h0 : t' =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω')] fun _ => (0 : ℝ)) :
    t =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω)] fun _ => (0 : ℝ) := by
  have h := section7_dilrobin_hausdorff_ae_pullback n (n - 1) μ hμ (frontier Ω') h0
  rw [section7_dilrobin_preimage_frontier μ hμ Ω Ω' hΩ'] at h
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩU ht, h] with x hx1 hx2
  rw [← hx1]
  exact hx2

/-- DIL-A2 core (phase-wise): the dilated phases satisfy the dilated weak form. -/
theorem section7_dilrobin_core (hA1 : dilation_h1_trace_statement) (n : ℕ) (hn : 2 ≤ n)
    (μ : ℝ) (hμ : 0 < μ)
    (Ω Ω' U U' V V' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D D' : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hbU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlU : Geometry.has_lipschitz_boundary U)
    (hbU' : Bornology.IsBounded (U' : Set (EuclideanSpace ℝ (Fin n))))
    (hlU' : Geometry.has_lipschitz_boundary U')
    (hbV : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin n))))
    (hlV : Geometry.has_lipschitz_boundary V)
    (hbV' : Bornology.IsBounded (V' : Set (EuclideanSpace ℝ (Fin n))))
    (hlV' : Geometry.has_lipschitz_boundary V')
    (hU' : (U' : Set (EuclideanSpace ℝ (Fin n))) = (fun x => μ • x) '' (U : Set (EuclideanSpace ℝ (Fin n))))
    (hV' : (V' : Set (EuclideanSpace ℝ (Fin n))) = (fun x => μ • x) '' (V : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin n))) = (fun x => μ • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD' : ∀ i, (D' i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hΩU : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (U : Set (EuclideanSpace ℝ (Fin n))))
    (hDU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier (U : Set (EuclideanSpace ℝ (Fin n))))
    (hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier (V : Set (EuclideanSpace ℝ (Fin n))))
    (hDsub : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (k : Fin 2 → ℝ)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (φ' : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω' : Set (EuclideanSpace ℝ (Fin n))))))
    (hφ : ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))), φ' (μ • x) = μ * φ x)
    (up : ↥(Sobolev.h1_subspace U)) (um : ↥(Sobolev.h1_subspace V))
    (h1 : (boundary_trace n hn U hbU hlU up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))] φ)
    (h2 : ∀ v : ↥(Sobolev.h1_subspace U),
      (boundary_trace n hn U hbU hlU v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))))]
        (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
      (∫ x, inner ℝ (up.val.snd x) (v.val.snd x) ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ * ∫ x, (boundary_trace n hn U hbU hlU up x -
          boundary_trace n hn V hbV hlV um x) * boundary_trace n hn U hbU hlU v x
            ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))) = 0)
    (h3 : ∀ w : ↥(Sobolev.h1_subspace V),
      (∑ i : Fin 2, ∫ x, k i * inner ℝ (um.val.snd x) (w.val.snd x)
        ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ * ∫ x, (boundary_trace n hn U hbU hlU up x -
          boundary_trace n hn V hbV hlV um x) * boundary_trace n hn V hbV hlV w x
            ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))) = 0) :
    ∃ (up' : ↥(Sobolev.h1_subspace U')) (um' : ↥(Sobolev.h1_subspace V')),
      (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        up'.val.fst (μ • x) = μ * up.val.fst x) ∧
      ((boundary_trace n hn U' hbU' hlU' up' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω' : Set (EuclideanSpace ℝ (Fin n)))))] φ') ∧
      (∀ v : ↥(Sobolev.h1_subspace U'),
        (boundary_trace n hn U' hbU' hlU' v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω' : Set (EuclideanSpace ℝ (Fin n)))))]
          (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) →
        (∫ x, inner ℝ (up'.val.snd x) (v.val.snd x) ∂volume.restrict (U' : Set (EuclideanSpace ℝ (Fin n)))) +
          (∑ i : Fin 2, (μ * γ)⁻¹ * ∫ x, (boundary_trace n hn U' hbU' hlU' up' x -
            boundary_trace n hn V' hbV' hlV' um' x) * boundary_trace n hn U' hbU' hlU' v x
              ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D' i : Set (EuclideanSpace ℝ (Fin n)))))) = 0) ∧
      (∀ w : ↥(Sobolev.h1_subspace V'),
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (um'.val.snd x) (w.val.snd x)
          ∂volume.restrict ((D' i) : Set (EuclideanSpace ℝ (Fin n)))) -
          (∑ i : Fin 2, (μ * γ)⁻¹ * ∫ x, (boundary_trace n hn U' hbU' hlU' up' x -
            boundary_trace n hn V' hbV' hlV' um' x) * boundary_trace n hn V' hbV' hlV' w x
              ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D' i : Set (EuclideanSpace ℝ (Fin n)))))) = 0) := by
  have hp := section7_dilrobin_push hA1 n hn μ hμ U U' hbU hlU hbU' hlU' hU' up
  have hm := section7_dilrobin_push hA1 n hn μ hμ V V' hbV hlV hbV' hlV' hV' um
  have hS : ∀ i, (fun x : EuclideanSpace ℝ (Fin n) => μ • x) ⁻¹'
      frontier (D' i : Set (EuclideanSpace ℝ (Fin n))) = frontier (D i : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i => section7_dilrobin_preimage_frontier μ hμ _ _ (hD' i)
  have ha := fun i => ae_restrict_of_ae_restrict_of_subset (hDU i) hp.choose_spec.2.2
  have hb := fun i => ae_restrict_of_ae_restrict_of_subset (hDV i) hm.choose_spec.2.2
  refine ⟨hp.choose, hm.choose, hp.choose_spec.1, ?_, ?_, ?_⟩
  · exact section7_dilrobin_datum_clause μ hμ _ _ _ hΩ' hΩU _ _ _ _ hp.choose_spec.2.2 h1 hφ
  · intro v' hv'
    have hv := section7_dilrobin_pull hA1 n hn μ hμ U U' hbU hlU hbU' hlU' hU' v'
    have hz := section7_dilrobin_zero_transfer μ hμ _ _ _ hΩ' hΩU _ _ hv.choose_spec.2 hv'
    exact section7_dilrobin_outer_clause (by omega) μ hμ γ _ _ hU'
      (fun i => frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
      (fun i => frontier (D' i : Set (EuclideanSpace ℝ (Fin n)))) hS _ _ _ _ _ _ _ _ _ _
      hp.choose_spec.2.1 hv.choose_spec.1 ha hb
      (fun i => ae_restrict_of_ae_restrict_of_subset (hDU i) hv.choose_spec.2) (h2 hv.choose hz)
  · intro w'
    have hw := section7_dilrobin_pull hA1 n hn μ hμ V V' hbV hlV hbV' hlV' hV' w'
    exact section7_dilrobin_incl_clause (by omega) μ hμ γ k
      (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
      (fun i => (D' i : Set (EuclideanSpace ℝ (Fin n)))) hD'
      (fun i => frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
      (fun i => frontier (D' i : Set (EuclideanSpace ℝ (Fin n)))) hS _ _ _ _ _ _ _ _ _ _
      (fun i => ae_restrict_of_ae_restrict_of_subset (hDsub i) hm.choose_spec.2.1)
      (fun i => ae_restrict_of_ae_restrict_of_subset (hDsub i) hw.choose_spec.1) ha hb
      (fun i => ae_restrict_of_ae_restrict_of_subset (hDV i) hw.choose_spec.2) (h3 hw.choose)

end PaperFormalization.Internal

end
