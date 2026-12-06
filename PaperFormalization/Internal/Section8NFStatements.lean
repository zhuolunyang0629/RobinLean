module

public import PaperFormalization.Internal.Section8NFCoeff
public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section3NeumannFormIdentity

/-! # Section 8, variable Neumann form: sub-statements of `s8_neumann_form_statement`

Proof-free statements, obtained from the constant-γ statements by the substitution rule:
`section3_is_local_robin_solution … γ h g u ↦ s8LocalSol … Γ h g u`,
`γ⁻¹ * ∫ X ↦ ∫ Γᵢ(t)⁻¹ * X` per face, `0 < γ ↦ 0 < γ₀` plus `s8FaceBonding R γ₀ Λ Γ` (after the datum
binders, in the order of `s8_neumann_form_statement`), coefficients `section3NF{Drift,Zeroth,Flux,Source} γ ↦
s8NF{Drift,Zeroth,Flux,Source} Γ`. The two premises about face measures and fibrewise traces are kept verbatim (γ-free).

* `s8_nf_c1_tests_statement`: copy of `section3_robin_c1_tests_statement`.
* `s8_nf_faces_statement`: copy of `section3_neumann_form_faces_statement`.
* `s8_nf_identity_statement`: copy of `section3_neumann_form_identity_statement`.

Compositions (`Section8NFAssembly`): `s8_nf_c1_tests_statement` → `s8_nf_faces_statement` → `s8_nf_identity_statement`, which together with the coefficient bounds give `s8_neumann_form_statement`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

/-- The weak identity of `s8LocalSol` (stated for C^∞ tests vanishing on the lateral cylinder)
extends to compactly supported C¹ tests vanishing on a collar of the lateral wall (no hypothesis on `Γ`). -/
@[expose] def s8_nf_c1_tests_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
    let T := Section2.boundary_trace n hn W hb hl
    let faceMeasure := fun i : Fin 2 =>
      (Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩
            frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∃ η : ℝ, 0 < η ∧
        ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0) →
      Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i : Fin 2, Integrable
        (fun x => (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)) (faceMeasure i)) ∧
      (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)
        ∂faceMeasure i = 0

/-- Face step. For `ψ = ζ ∘ Ψ⁻¹`, the two weighted Robin face terms equal `r^(n-2)` times the variable
Neumann form minus its principal part. -/
@[expose] def s8_nf_faces_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (γ₀ Λ R c₁ c₂ ε : ℝ),
    0 < β → 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  (∀ (i : Fin 2),
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫ t in Metric.ball 0 R,
            f (a + Q.symm (WithLp.toLp 2
              (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
        (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫⁻ t in Metric.ball 0 R,
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
              f (a + Q.symm (WithLp.toLp 2
                (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))) →
  (let X := section4FlatteningMap ε (h 0) (h 1) a Q
      let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
      let v := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        V (Q.symm (WithLp.toLp 2 (t, z)))
      let dv := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
      let tr := fun (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) =>
        Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
        ∀ w : ℝ → ℝ,
          w =ᵐ[volume.restrict (Set.Ioo (-ε) ε)] v t →
          ContinuousOn w (Set.Icc (-ε) ε) →
          (∀ z₁ ∈ Set.Icc (-ε) ε, ∀ z₂ ∈ Set.Icc (-ε) ε,
            w z₂ - w z₁ = ∫ z in z₁..z₂, dv t z) →
          w ε = tr 0 t ∧ w (-ε) = tr 1 t) →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, ψ x =
        if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0) →
      ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
        r ^ (n - 2) * ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
            w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)) -
          (∫ z in P, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
            s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z) -
          ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z)))

/-- The identity. For the coefficients of `Section8NFCoeff`, the pulled-back variable local Robin solution
satisfies the Neumann-form identity on the base slab, for smooth compactly supported tests in the open cylinder;
the two premises before `ξ` (face measures and fibrewise traces) are as in `section3_neumann_form_identity_statement`. -/
@[expose] def s8_nf_identity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (γ₀ Λ R c₁ c₂ ε : ℝ),
    0 < β → 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  (∀ (i : Fin 2),
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫ t in Metric.ball 0 R,
            f (a + Q.symm (WithLp.toLp 2
              (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
        (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫⁻ t in Metric.ball 0 R,
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
              f (a + Q.symm (WithLp.toLp 2
                (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))) →
  (let X := section4FlatteningMap ε (h 0) (h 1) a Q
      let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
      let v := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        V (Q.symm (WithLp.toLp 2 (t, z)))
      let dv := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
      let tr := fun (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) =>
        Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
        ∀ w : ℝ → ℝ,
          w =ᵐ[volume.restrict (Set.Ioo (-ε) ε)] v t →
          ContinuousOn w (Set.Icc (-ε) ε) →
          (∀ z₁ ∈ Set.Icc (-ε) ε, ∀ z₂ ∈ Set.Icc (-ε) ε,
            w z₂ - w z₁ = ∫ z in z₁..z₂, dv t z) →
          w ε = tr 0 t ∧ w (-ε) = tr 1 t) →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
      ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z) =
        ∫ z in P, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
          s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z

end PaperFormalization.Internal

end
