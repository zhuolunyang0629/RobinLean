module

public import PaperFormalization.Internal.Section7MainDilRobinMeasure
public import PaperFormalization.Internal.Section7MainStatementsUnit

/-! # DIL-A2, transport of the phases and of test functions (from DIL-A1)

From `dilation_h1_trace_statement` (DIL-A1): an `H¹(W)` pair `w` gives the `H¹(μ W)` pair `w′ = μ w(·/μ)`
(gradient unchanged at corresponding points, trace `× μ` at corresponding boundary points), and every
`H¹(μ W)` test pair `v′` comes from an `H¹(W)` pair `v` with `∇v′(μ x) = μ⁻¹ ∇v(x)` and equal traces at
corresponding boundary points. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- `μ⁻¹ • (μ • W) = W`. -/
theorem section7_dilrobin_inv_image {d : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => μ • x) '' W) :
    W = (fun x => μ⁻¹ • x) '' W' := by
  rw [hW', Set.image_image]
  conv_lhs => rw [← Set.image_id W]
  congr 1
  funext x
  rw [inv_smul_smul₀ hμ.ne', id]

/-- Volume a.e. relation `f(μ⁻¹ y) = μ⁻¹⁻¹ f′(y)` on `W′ = μ W`, read at `y = μ x`. -/
theorem section7_dilrobin_pull_ae_volume {d : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => μ • x) '' W)
    (f f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ∀ᵐ y ∂volume.restrict W', f (μ⁻¹ • y) = μ⁻¹⁻¹ • f' y) :
    ∀ᵐ x ∂volume.restrict W, f' (μ • x) = μ⁻¹ • f x := by
  have h2 := section7_dilrobin_volume_ae_pullback d μ hμ W' h
  rw [section7_dilrobin_preimage μ hμ W W' hW'] at h2
  filter_upwards [h2] with x hx
  rw [inv_smul_smul₀ hμ.ne' x, inv_inv] at hx
  rw [hx, inv_smul_smul₀ hμ.ne']

/-- `𝓗^{m}` a.e. relation `f(μ⁻¹ y) = f′(y)` on `∂W′`, `W′ = μ W`, read at `y = μ x`. -/
theorem section7_dilrobin_pull_ae_frontier {d : ℕ} (m : ℕ) (μ : ℝ) (hμ : 0 < μ)
    (W W' : Set (EuclideanSpace ℝ (Fin d))) (hW' : W' = (fun x => μ • x) '' W)
    (f f' : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ∀ᵐ y ∂(Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier W'), f (μ⁻¹ • y) = f' y) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier W), f' (μ • x) = f x := by
  have h3 := section7_dilrobin_hausdorff_ae_pullback d m μ hμ (frontier W') h
  rw [section7_dilrobin_preimage_frontier μ hμ W W' hW'] at h3
  filter_upwards [h3] with x hx
  rw [inv_smul_smul₀ hμ.ne' x] at hx
  exact hx.symm

/-- DIL-A1 applied to `μ • w`: the dilated pair `w′ = μ w(·/μ)` with its gradient and trace relations. -/
theorem section7_dilrobin_push (hA1 : dilation_h1_trace_statement) (n : ℕ) (hn : 2 ≤ n)
    (μ : ℝ) (hμ : 0 < μ) (W W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hb' : Bornology.IsBounded (W' : Set (EuclideanSpace ℝ (Fin n))))
    (hl' : Geometry.has_lipschitz_boundary W')
    (hW' : (W' : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (W : Set (EuclideanSpace ℝ (Fin n))))
    (w : ↥(Sobolev.h1_subspace W)) :
    ∃ w' : ↥(Sobolev.h1_subspace W'),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w'.val.fst (μ • x) = μ * w.val.fst x) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w'.val.snd (μ • x) = w.val.snd x) ∧
      (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
        boundary_trace n hn W' hb' hl' w' (μ • x) = μ * boundary_trace n hn W hb hl w x) := by
  have h := hA1 n hn μ hμ W W' hb hl hb' hl' hW' (μ • w)
  refine ⟨h.choose, ?_, ?_, ?_⟩
  · have h1 : ⇑((μ • w).val.fst) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        μ • ⇑(w.val.fst) := Lp.coeFn_smul μ w.val.fst
    filter_upwards [h.choose_spec.1, h1] with x hx hx1
    rw [hx, hx1, Pi.smul_apply, smul_eq_mul]
  · have h2 : ⇑((μ • w).val.snd) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        μ • ⇑(w.val.snd) := Lp.coeFn_smul μ w.val.snd
    filter_upwards [h.choose_spec.2.1, h2] with x hx hx2
    rw [hx, hx2, Pi.smul_apply, inv_smul_smul₀ hμ.ne']
  · have h3 : ⇑(boundary_trace n hn W hb hl (μ • w)) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        μ • ⇑(boundary_trace n hn W hb hl w) := by
      rw [map_smul]
      exact Lp.coeFn_smul μ _
    filter_upwards [h.choose_spec.2.2, h3] with x hx hx3
    exact hx.trans hx3

/-- DIL-A1 applied with `μ⁻¹`: every test pair on `μ W` is the dilation of a test pair on `W`. -/
theorem section7_dilrobin_pull (hA1 : dilation_h1_trace_statement) (n : ℕ) (hn : 2 ≤ n)
    (μ : ℝ) (hμ : 0 < μ) (W W' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hb' : Bornology.IsBounded (W' : Set (EuclideanSpace ℝ (Fin n))))
    (hl' : Geometry.has_lipschitz_boundary W')
    (hW' : (W' : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (W : Set (EuclideanSpace ℝ (Fin n))))
    (v' : ↥(Sobolev.h1_subspace W')) :
    ∃ v : ↥(Sobolev.h1_subspace W),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        v'.val.snd (μ • x) = μ⁻¹ • v.val.snd x) ∧
      (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
        boundary_trace n hn W' hb' hl' v' (μ • x) = boundary_trace n hn W hb hl v x) := by
  have hW := section7_dilrobin_inv_image μ hμ _ _ hW'
  have h := hA1 n hn μ⁻¹ (inv_pos.mpr hμ) W' W hb' hl' hb hl hW v'
  exact ⟨h.choose, section7_dilrobin_pull_ae_volume μ hμ _ _ hW' _ _ h.choose_spec.2.1,
    section7_dilrobin_pull_ae_frontier (n - 1) μ hμ _ _ hW' _ _ h.choose_spec.2.2⟩

end PaperFormalization.Internal

end
