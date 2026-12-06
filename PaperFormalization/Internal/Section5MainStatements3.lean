module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.Section5H10
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic

/-! # Theorems 1.1 / 1.5: statements of the intermediate steps (part 3)

Proof-free statements of the intermediate steps of the proofs of Theorems 1.1 and 1.5, together with
the reflection-invariance lemma `inclusion_reflection_invariant_statement`. The statements of Lemma 5.5,
the Section 2 inclusion-regularity theorem, Proposition 5.1 and Lemma 5.6 are imported rather than
restated. Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Thick regime: for `ε ≥ η` (η fixed before C), every `C¹` representative of `u₊` on `U` has
`|∇v| ≤ C·sup_{∂Ω}|f|` on `Ω_{R₀/2}`. Proof: `section2_separated_local_regularity` at faces with
radius `r = min(η,1)/8`, interior `gt836_interior_c1beta` + `section2_weak_harmonic_exterior` at gap
points at distance `≥ r` from `D₀ ∪ D₁`, and the bridge lemmas between the formulations. Conditional on GT 8.36,
the Dong–Li Theorem 2.6 identity and the Evans–Morrey estimate. -/
def thick_gap_gradient_statement : Prop :=
  GT836V12.gt836_variable_statement → dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (μ R₀ k₀ c₁ : ℝ) (hμ : 0 < μ) (hR₀ : 0 < R₀)
    (hk₀ : 0 < k₀) (hc₁ : 0 < c₁)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω),
  ∀ (γ₀ : ℝ) (hγ₀ : 0 < γ₀) (η : ℝ), 0 < η →
  ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hthick : η ≤ ε)
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hclearance_one : ∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let U : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
  ∀ (hgap_chart : Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) (hk_lower : ∀ i, k₀ ≤ k i),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hf_c11 : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v U →
    v =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∀ x ∈ Section3.section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ENNReal.ofReal ‖fderiv ℝ v x‖ ≤
      ENNReal.ofReal C * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f

/-- The package form of the Lemma 5.6 conclusion (abbreviation only). The part of the frozen Lemma 5.6 conclusion after the local
solution `w` that the iteration consumes: flattened function, weak gradient, reduced function `vbar`
on `ball 0 R₀`, the forcing `F, G̃₁, G̃₂`, the reduced equation and the a.e. pointwise bounds. -/
def l56_package (n : ℕ) (hn : 2 ≤ n) (R₀ μ γ ε : ℝ) (β : ℝ≥0) (C : ℝ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (w : ↥(Sobolev.h1_subspace W)) (k : Fin 2 → ℝ) : Prop :=
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let vFlat : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w.val.fst (X y)
  ∃ (Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R₀ ∧ |(Q y).snd| < ε} ∧
  ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    MemLp vFlat 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y vFlat DV ∧
  let ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∃ vbar : ↥(Sobolev.h1_subspace ball),
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => vFlat (Q.symm (WithLp.toLp 2 (t, z)))
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (Gtilde₁ Gtilde₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    MemLp F 2 (volume.restrict (Metric.ball 0 R₀)) ∧
    LocallyIntegrableOn Gtilde₁ (Metric.ball 0 R₀) volume ∧
    LocallyIntegrableOn Gtilde₂ (Metric.ball 0 R₀) volume ∧
    section5_is_reduced_solution ball ε μ γ hε hμ hγ vbar F (fun t => Gtilde₁ t + Gtilde₂ t) ∧
    (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀),
      IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
      vbar.val.fst t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
      vbar.val.snd t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
      ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
          ENNReal.ofReal |e t| * ENNReal.ofReal ‖vbar.val.snd t‖) ∧
      ENNReal.ofReal |Gtilde₁ t| ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |vbar.val.fst t|) + ENNReal.ofReal (‖t‖ ^ 2)) ∧
      (μ * γ ≠ 1 → |Gtilde₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * γ = 1 → |Gtilde₂ t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖))

end PaperFormalization.Internal

end
