module

public import PaperFormalization.Internal.Section7LinearSolutionReflAux
public import PaperFormalization.Internal.Section2PhaseFacts
import Mathlib.Tactic.FinCases

/-! # Section 7, Lemma 7.3: reflected elements and test functions

The scaled reflection `s · a ∘ R` of an `H¹(W)` element with its trace, reflected test functions,
piecewise elements with prescribed phases, and the invariance of `D 0 ⊔ D 1`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Section2

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- A piecewise element with prescribed phases. -/
theorem section7_linear_piecewise_mk {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (a : ↥(h1_subspace (⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))))
    (b : ↥(h1_subspace (D 0 ⊔ D 1))) :
    ∃ w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      w.val.fst = a.val ∧ w.val.snd = b.val :=
  ⟨⟨WithLp.toLp 2 (a.val, b.val), ⟨a.property, b.property⟩⟩, rfl, rfl⟩

/-- Jump of the reflected traces. -/
theorem section7_linear_refl_jump_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} {s : ℝ}
    {R : α → α} {a b a' b' : α → ℝ} (ha : a =ᵐ[ν] fun x => s * a' (R x))
    (hb : b =ᵐ[ν] fun x => s * b' (R x)) :
    ∀ᵐ x ∂ν, a x - b x = s * (a' (R x) - b' (R x)) := by
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]
  ring

/-- One element: the scaled reflection `b = s · a ∘ R` with its trace. -/
theorem section7_linear_refl_element {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl :
        Geometry.has_lipschitz_boundary W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (W : Set
        (EuclideanSpace ℝ (Fin n))))
    (s : ℝ) (a : ↥(h1_subspace W)) :
    ∃ b : ↥(h1_subspace W),
      (boundary_trace n hn W hb hl b : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set
            (EuclideanSpace ℝ (Fin n))))]
        (fun x => s * (boundary_trace n hn W hb hl a : EuclideanSpace ℝ (Fin n) → ℝ)
            (gt836ReflectionIsometry j x)) ∧
      (b.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))]
        (fun x => s * a.val.fst (gt836ReflectionIsometry j x)) ∧
      (b.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))]
        (fun x => s • (gt836ReflectionIsometry j).symm (a.val.snd (gt836ReflectionIsometry j x))) :=
            by
  have hC := section7_linear_exists_refl_clm j hWR s
  exact ⟨hC.choose a, section7_linear_trace_reflection n hn j W hb hl hWR s a (hC.choose a)
    (hC.choose_spec a).1, (hC.choose_spec a).1, (hC.choose_spec a).2⟩

/-- Reflected test functions of one phase, with their traces. -/
theorem section7_linear_refl_tests {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl :
        Geometry.has_lipschitz_boundary W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ x ∈ (W : Set
        (EuclideanSpace ℝ (Fin n))))
    (v : ↥(h1_subspace W)) :
    ∃ v' : ↥(h1_subspace W),
      (boundary_trace n hn W hb hl v' : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set
            (EuclideanSpace ℝ (Fin n))))]
        (fun x => (boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ)
            (gt836ReflectionIsometry j x)) ∧
      (v'.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))]
        (fun x => (gt836ReflectionIsometry j).symm (v.val.snd (gt836ReflectionIsometry j x))) := by
  have h := section7_linear_refl_element hn j hb hl hWR 1 v
  exact ⟨h.choose, h.choose_spec.1.trans (Filter.EventuallyEq.of_eq (funext fun x => one_mul _)),
    h.choose_spec.2.2.trans (Filter.EventuallyEq.of_eq (funext fun x => one_smul ℝ _))⟩

/-- Replace `R.symm` by `R` in an a.e. identity. -/
theorem section7_linear_symm_ae {n : ℕ} (j : Fin n) {μ : Measure (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {G H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : G =ᵐ[μ] fun x => s • (gt836ReflectionIsometry j).symm (H (gt836ReflectionIsometry j x))) :
    ∀ᵐ x ∂μ, G x = s • gt836ReflectionIsometry j (H (gt836ReflectionIsometry j x)) := by
  simp only [gt836ReflectionIsometry_symm] at h
  exact h

/-- Invariance of `D 0 ⊔ D 1`. -/
theorem section7_linear_refl_sup {n : ℕ} (j : Fin n) (D : Fin 2 → TopologicalSpace.Opens
    (EuclideanSpace ℝ (Fin n)))
    (hDR : ∀ i x, gt836ReflectionIsometry j x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (D i : Set (EuclideanSpace ℝ (Fin n)))) :
    ∀ x, gt836ReflectionIsometry j x ∈ ((D 0 ⊔ D 1 : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
          (EuclideanSpace ℝ (Fin n))) := by
  intro x
  rw [TopologicalSpace.Opens.coe_sup]
  simp only [Set.mem_union, hDR]

/-- `D i ⊆ D 0 ⊔ D 1`. -/
theorem section7_linear_sub_sup {n : ℕ} (D : Fin 2 → TopologicalSpace.Opens
    (EuclideanSpace ℝ (Fin n))) (i : Fin 2) :
    (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((D 0 ⊔ D 1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set
          (EuclideanSpace ℝ (Fin n))) := by
  fin_cases i
  · exact SetLike.coe_subset_coe.2 le_sup_left
  · exact SetLike.coe_subset_coe.2 le_sup_right

end PaperFormalization.Internal

end
