module

public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.GT836ReflectionGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Connected.Basic

/-! # Section 7, Lemma 7.3 (`linear_lower`): exact statement and top-level contracts

`linear_lower_statement` is the exact statement of Lemma 7.3. The two top-level contracts are

* `section7_linear_reflection_statement`: a Robin solution in a configuration invariant under the
  coordinate reflection `R = gt836ReflectionIsometry j`, with datum `φ = g` a.e. and `g ∘ R = s g` (`s = ±1`),
  satisfies `u ∘ R = s u` and `∇u ∘ R = s R ∇u` a.e. in both phases (transport of the Robin solution under `R` plus uniqueness);
* `section7_linear_positive_half_statement`: in the Lemma 7.3 configuration, an odd Robin
  solution satisfies the two lower bounds on the half space `{x₁ ≥ 0}`.

Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- **Exact statement of Lemma 7.3** (`linear_lower`). -/
def linear_lower_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ →
  ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (ε : ℝ) (hε : 0 < ε), ε < 1 / 4 →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1, Metric.isOpen_ball⟩
  ∀ (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ),
  (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] (fun x => x i₁) →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  (∀ᵐ x ∂volume.restrict U, 0 ≤ x i₁ → x i₁ ≤ u.val.fst.fst x) ∧
  (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
    0 ≤ x i₁ → x i₁ / (1 + k i * γ) ≤ u.val.snd.fst x) ∧
  (∀ᵐ x ∂volume.restrict U, x i₁ ≤ 0 → u.val.fst.fst x ≤ x i₁) ∧
  (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
    x i₁ ≤ 0 → u.val.snd.fst x ≤ x i₁ / (1 + k i * γ))

/-- **Reflection symmetry (odd case).** If the coordinate reflection
`R = gt836ReflectionIsometry j` maps `Ω`, `D 0` and `D 1` onto themselves, the domains are connected, and
the datum is a.e. a function `g` with `g ∘ R = s g` (`s = ±1`), then every Robin solution satisfies
`u ∘ R = s u` and `∇u ∘ R = s R ∇u` almost everywhere in both phases. -/
def section7_linear_reflection_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) →
  (∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n) (s : ℝ),
  (s = 1 ∨ s = -1) →
  (∀ x, gt836ReflectionIsometry j x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
    x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i x, gt836ReflectionIsometry j x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔
    x ∈ (D i : Set (EuclideanSpace ℝ (Fin n)))) →
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  let V : Set (EuclideanSpace ℝ (Fin n)) := (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
  (∀ x, g (gt836ReflectionIsometry j x) = s * g x) →
  (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] g →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk φ u →
  (∀ᵐ x ∂volume.restrict U,
    u.val.fst.fst (gt836ReflectionIsometry j x) = s * u.val.fst.fst x) ∧
  (∀ᵐ x ∂volume.restrict U,
    u.val.fst.snd (gt836ReflectionIsometry j x) = s • gt836ReflectionIsometry j (u.val.fst.snd x)) ∧
  (∀ᵐ x ∂volume.restrict V,
    u.val.snd.fst (gt836ReflectionIsometry j x) = s * u.val.snd.fst x) ∧
  (∀ᵐ x ∂volume.restrict V,
    u.val.snd.snd (gt836ReflectionIsometry j x) = s • gt836ReflectionIsometry j (u.val.snd.snd x))

/-- **Positivity step.** In the Lemma 7.3 configuration (same binders as `linear_lower_statement`),
a Robin solution that is odd in `x₁` (values and gradients, both phases; the output of Node ODD with
`j = i₁`, `s = -1`) satisfies the two lower bounds on the closed half space `{x₁ ≥ 0}`. -/
def section7_linear_positive_half_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ →
  ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (ε : ℝ) (hε : 0 < ε), ε < 1 / 4 →
  let i₁ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let iₙ : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let eₙ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iₙ (1 : ℝ)
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5, Metric.isOpen_ball⟩
  let D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := fun i =>
    ⟨Metric.ball ((if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • eₙ) 1, Metric.isOpen_ball⟩
  ∀ (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ),
  (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] (fun x => x i₁) →
  ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  (∀ᵐ x ∂volume.restrict U,
    u.val.fst.fst (gt836ReflectionIsometry i₁ x) = -u.val.fst.fst x) →
  (∀ᵐ x ∂volume.restrict U,
    u.val.fst.snd (gt836ReflectionIsometry i₁ x) = -gt836ReflectionIsometry i₁ (u.val.fst.snd x)) →
  (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
    u.val.snd.fst (gt836ReflectionIsometry i₁ x) = -u.val.snd.fst x) →
  (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
    u.val.snd.snd (gt836ReflectionIsometry i₁ x) = -gt836ReflectionIsometry i₁ (u.val.snd.snd x)) →
  (∀ᵐ x ∂volume.restrict U, 0 ≤ x i₁ → x i₁ ≤ u.val.fst.fst x) ∧
  (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
    0 ≤ x i₁ → x i₁ / (1 + k i * γ) ≤ u.val.snd.fst x)

end PaperFormalization.Internal

end
