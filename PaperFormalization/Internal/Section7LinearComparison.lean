module

public import PaperFormalization.Internal.Section7LinearSmoothElement
public import PaperFormalization.Internal.Section7LinearPosAux

/-! # Section 7, Lemma 7.3: the comparison function in the inclusions

A smooth compactly supported function equal to `bᵢ x_j` near each of two disjoint compact sets `Kᵢ ⊇ closure Dᵢ`
gives `v₋ ∈ H¹(V)` with `v₋ = bᵢ x_j`, `∇v₋ = bᵢ e_j` a.e. on `Dᵢ`, `Tr v₋ = bᵢ x_j` on `∂Dᵢ`, and `v₋` odd. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- A function equal to `a i x_j` near each of two disjoint compact sets `K i`, as an `H¹(W)` element. -/
theorem section7_linear_h1_two_linear {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (K : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, IsCompact (K i)) (hdisj : Disjoint (K 0) (K 1)) (a : Fin 2 → ℝ) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → ℝ) (v : ↥(h1_subspace W)),
      (∀ i, ∀ x ∈ K i, F =ᶠ[𝓝 x] (fun y => a i * y j)) ∧
      (∀ i,
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ K i → v.val.fst x = a i * x
          j) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ K i →
        v.val.snd x = a i • EuclideanSpace.single j (1 : ℝ)) ∧
      (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure
          (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n)))), x ∈ K i →
        (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) x = a i * x j)) ∧
      (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))] F := by
  have h0 := exists_contDiff_compact_cutoff_of_isCompact
    (U := ⟨(K 1)ᶜ, (hK 1).isClosed.isOpen_compl⟩) (hK 0) (fun x hx hx' => Set.disjoint_left.1 hdisj
        hx hx')
  have h1 := exists_contDiff_compact_cutoff_of_isCompact
    (U := ⟨(K 0)ᶜ, (hK 0).isClosed.isOpen_compl⟩) (hK 1) (fun x hx hx' => Set.disjoint_left.1 hdisj
        hx' hx)
  have hproj : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => x j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff : ContDiff ℝ ∞ _)
  have hF : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) =>
      a 0 * y j * h0.choose y + a 1 * y j * h1.choose y) :=
    ((contDiff_const.mul hproj).mul h0.choose_spec.1).add ((contDiff_const.mul hproj).mul
        h1.choose_spec.1)
  have hFc : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
      a 0 * y j * h0.choose y + a 1 * y j * h1.choose y) :=
    h0.choose_spec.2.1.mul_left.add h1.choose_spec.2.1.mul_left
  have hv := section7_linear_h1_of_smooth hn hb hl hF hFc
  have hloc := section7_linear_two_cutoff_local j K h0.choose h1.choose h0.choose_spec.2.2.2.1
    h1.choose_spec.2.2.2.1 (fun x hx h => h0.choose_spec.2.2.1 h hx) (fun x hx h =>
        h1.choose_spec.2.2.1 h hx) a
  exact ⟨_, hv.choose, hloc, fun i => section7_linear_local_linear_ae hn j hb hl (K i) (a i) (hloc
      i)
    hv.choose hv.choose_spec.1 hv.choose_spec.2.1 hv.choose_spec.2.2, hv.choose_spec.1⟩

/-- Restriction of a conditional a.e. statement to a subset of the condition set. -/
theorem section7_linear_ae_restrict_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V D K : Set α} {P : α → Prop} (hD : MeasurableSet D) (hDV : D ⊆ V) (hDK : D ⊆ K)
    (h : ∀ᵐ x ∂μ.restrict V, x ∈ K → P x) : ∀ᵐ x ∂μ.restrict D, P x := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hDV h, ae_restrict_mem hD] with x h1 hx
  exact h1 (hDK hx)

/-- A function equal to `a i x_j` near `K i ⊇ D i` is odd on `V = ⋃ D i` for reflection-invariant `D i`. -/
theorem section7_linear_two_linear_odd {n : ℕ} (j : Fin n) {V : Set (EuclideanSpace ℝ (Fin n))}
    (D K : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (a : Fin 2 → ℝ) {F : EuclideanSpace ℝ (Fin n) →
        ℝ}
    (hloc : ∀ i, ∀ x ∈ K i, F =ᶠ[𝓝 x] (fun y => a i * y j)) (hDK : ∀ i, D i ⊆ K i)
    (hVD : ∀ x ∈ V, ∃ i, x ∈ D i)
    (hDR : ∀ i x, gt836ReflectionIsometry j x ∈ D i ↔ x ∈ D i) :
    ∀ x ∈ V, F (gt836ReflectionIsometry j x) = -F x := by
  intro x hx
  obtain ⟨i, hi⟩ := hVD x hx
  have e1 := (hloc i x (hDK i hi)).self_of_nhds
  have e2 := (hloc i _ (hDK i ((hDR i x).2 hi))).self_of_nhds
  rw [e1, e2]
  simp only [gt836ReflectionIsometry_apply, ite_true]
  ring

/-- The comparison function `v₋` on `V = D 0 ∪ D 1`. -/
theorem section7_linear_comparison_minus {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary V) (D : Fin 2 → TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n)))
    (K : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, IsCompact (K i)) (hdisj : Disjoint (K 0) (K 1))
    (hDK : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ K i)
    (hfK : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ K i)
    (hDsub : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ V)
    (hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (V : Set
        (EuclideanSpace ℝ (Fin n))))
    (hVD : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ∃ i, x ∈ (D i : Set
        (EuclideanSpace ℝ (Fin n))))
    (hVR : ∀ x, gt836ReflectionIsometry j x ∈ (V : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (V : Set (EuclideanSpace ℝ (Fin n))))
    (hDR : ∀ i x, gt836ReflectionIsometry j x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (D i : Set (EuclideanSpace ℝ (Fin n)))) (b : Fin 2 → ℝ) :
    ∃ v : ↥(h1_subspace V),
      (∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
        (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x) = -v.val.fst x) ∧
      (∀ i, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))), v.val.fst x = b i * x j) ∧
      (∀ i, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
        v.val.snd x = b i • EuclideanSpace.single j (1 : ℝ)) ∧
      (∀ i, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure
          (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))),
        (Section2.boundary_trace n hn V hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) x = b i * x j) := by
  have hm := section7_linear_h1_two_linear hn j hb hl K hK hdisj b
  have hF := hm.choose_spec.choose_spec
  exact ⟨hm.choose_spec.choose, section7_linear_odd_of_eq j V.isOpen.measurableSet hVR hF.2.2
    (section7_linear_two_linear_odd j (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) K b hF.1 hDK
        hVD hDR),
    fun i => section7_linear_ae_restrict_sub (D i).isOpen.measurableSet (hDsub i) (hDK i) (hF.2.1
        i).1,
    fun i => section7_linear_ae_restrict_sub (D i).isOpen.measurableSet (hDsub i) (hDK i) (hF.2.1
        i).2.1,
    fun i => section7_linear_ae_restrict_sub isClosed_frontier.measurableSet (hDV i) (hfK i) (hF.2.1
        i).2.2⟩

end PaperFormalization.Internal

end
