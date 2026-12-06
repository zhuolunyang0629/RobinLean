module

public import PaperFormalization.Internal.Section7LinearStatements
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Section 7, Lemma 7.3: lower-level contracts

Proof-free contracts for the sub-steps of the two top-level contracts of `Section7LinearStatements`.

* The odd-symmetry step splits into `section7_linear_trace_reflection_statement` (the chosen trace commutes
  with the reflection), `section7_linear_uniqueness_statement` (two Robin solutions with a.e. equal data
  coincide) and the volume / surface change of variables under `R` (no separate contract).
* The positivity step uses `section7_linear_zero_extension_statement` (the half-space cut of an odd
  `W^{1,1}_loc` function keeps the cut weak gradient), `section7_linear_half_trace_statement` (the trace
  of the cut is the cut of the trace) and `section7_linear_ball_green_statement` (Gauss–Green on a
  ball for a constant field and the Euclidean Hausdorff surface measure), then density and the energy
  argument (L5, as `section2_energy_vanishing` + `section2_piecewise_rigidity`).

Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- **Zero extension across `{x_j = 0}`.** On a reflection-invariant open set, the cut
`1_{x_j > 0} f` of an a.e. odd function `f` with weak gradient `G` has weak gradient `1_{x_j > 0} G`. -/
def section7_linear_zero_extension_statement : Prop :=
  ∀ (n : ℕ) (j : Fin n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
    x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
  Sobolev.has_weak_gradient_on W f G →
  (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
    f (gt836ReflectionIsometry j x) = -f x) →
  Sobolev.has_weak_gradient_on W ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator f)
    ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator G)

/-- **Trace of the cut.** On a bounded Lipschitz domain whose frontier meets `{x_j = 0}` in an
`H^{n-1}`-null set, if `z ∈ H¹(W)` equals `1_{x_j > 0} w` a.e. then `Tr z = 1_{x_j > 0} Tr w` a.e. on the
frontier. -/
def section7_linear_half_trace_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
    (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | x j = 0}) = 0 →
  ∀ (w z : ↥(Sobolev.h1_subspace W)),
  (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
    {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (Section2.boundary_trace n hn W hb hl z : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
    {x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator
      (Section2.boundary_trace n hn W hb hl w : EuclideanSpace ℝ (Fin n) → ℝ)

/-- **Trace and reflection.** On a bounded Lipschitz reflection-invariant domain, the trace of
`s · u ∘ R` is `s · (Tr u) ∘ R`. -/
def section7_linear_trace_reflection_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
    x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (s : ℝ) (u v : ↥(Sobolev.h1_subspace W)),
  (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
    (fun x => s * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x)) →
  (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
    (fun x => s * (Section2.boundary_trace n hn W hb hl u : EuclideanSpace ℝ (Fin n) → ℝ)
      (gt836ReflectionIsometry j x))

/-- **Gauss–Green on a ball.** For a `C¹` function `F`, the integral of `∂_j F` over the ball
`B_r(c)` is the flux `∫_{∂B_r(c)} F ν_j dH^{n-1}` with the outer normal `ν = (x - c)/r`. -/
def section7_linear_ball_green_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
  ∀ (F : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 F →
  (∫ x in Metric.ball c r, fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) =
    ∫ x, F x * ((x j - c j) / r) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere c r)

/-- **Uniqueness.** Two Robin solutions with a.e. equal data coincide (connected domains). -/
def section7_linear_uniqueness_statement : Prop :=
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
  ∀ (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ ψ : Lp ℝ 2 SΩ), (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[SΩ] ψ →
  ∀ (u w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk φ u →
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ hγ k hk ψ w →
  u = w

/-- **Transport of the solution.** In a reflection-invariant configuration with datum `φ = g` a.e.,
`g ∘ R = s g` (`s = ±1`), the reflected function `s · u ∘ R` (gradient `s R (∇u ∘ R)`) of a Robin solution is
again a Robin solution with the same datum. -/
def section7_linear_solution_reflection_statement : Prop :=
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
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (j : Fin n) (s : ℝ),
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
  ∃ w : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ w ∧
    (∀ᵐ x ∂volume.restrict U,
      w.val.fst.fst x = s * u.val.fst.fst (gt836ReflectionIsometry j x)) ∧
    (∀ᵐ x ∂volume.restrict U,
      w.val.fst.snd x = s • gt836ReflectionIsometry j (u.val.fst.snd (gt836ReflectionIsometry j x))) ∧
    (∀ᵐ x ∂volume.restrict V,
      w.val.snd.fst x = s * u.val.snd.fst (gt836ReflectionIsometry j x)) ∧
    (∀ᵐ x ∂volume.restrict V,
      w.val.snd.snd x = s • gt836ReflectionIsometry j (u.val.snd.snd (gt836ReflectionIsometry j x)))

end PaperFormalization.Internal

end
