module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section4BoundsGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Statements of the explicit dimensional reduction and of the boundary and placement bridges used in the proof of
Lemma 5.5. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The dimensional reduction of Section 4 (`Frozen/Section4DimensionalReduction.lean`) with its explicit constant
`section4BoundsConstant γ M` (antitone in γ) in place of `∃ C`. -/
@[expose] def section5_dimensional_reduction_explicit_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  let C : ℝ := Internal.section4BoundsConstant γ M
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∃ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
    (fun i => (h i).val) g u →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  ∃ Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)), (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} ∧
  ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
  MemLp V 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
  MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y V DV ∧
  ∃ B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))), (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) = Metric.ball 0 R ∧
  ∃ (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))),
  MemLp b 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp Db 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧ Sobolev.has_weak_gradient_on B b Db ∧
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => V (Q.symm (WithLp.toLp 2 (t, z)))
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let c : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z =>
    (-2 * ε) • gradient (h 1).val t -
      (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let T := Section2.boundary_trace n hn W hb hl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  MemLp F 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume ∧
  (∀ᵐ t ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))),
    IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) ∧
    b t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
    Db t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
    F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t ∧
    G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) ∧
    G₂ t = -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t ∧
    ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
       ENNReal.ofReal |e t| * ENNReal.ofReal ‖Db t‖) ∧
    ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
       ENNReal.ofReal (‖t‖ ^ 2 * |b t|))) ∧
  (∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) +
    (∫ t, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) = 0)

/-- A C²,σ graph chart (the `hB_c2σ` form of Lemma 5.5) gives the Section 2 C¹,β boundary for every β ≤ 1. -/
@[expose] def section5_c2sigma_chart_c1beta_boundary_statement : Prop :=
  ∀ (n : ℕ) (σ β : ℝ≥0), β ≤ 1 →
  ∀ (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z)) →
  Section2.section2_has_c1beta_boundary β B

/-- C¹,¹ boundary gives the Section 2 C¹,β boundary for every β ≤ 1. -/
@[expose] def section5_c11_c1beta_boundary_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0), β ≤ 1 → ∀ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Geometry.has_c11_boundary Ω → Section2.section2_has_c1beta_boundary β Ω

/-- The essential boundary norm used by the Section 2 estimates is dominated by the pointwise `Aφ` of Lemma 5.5. -/
@[expose] def section5_ess_sup_le_sup_statement : Prop :=
  ∀ (n : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  let SΩ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  ∀ (φ : Lp ℝ 2 SΩ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
  f =ᵐ[SΩ] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
  eLpNorm φ ∞ SΩ ≤ Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f

/-- Placement transport: connected inclusions, faces on the actual inclusion frontiers, and the
rigid-placement form consumed by the inclusion Hölder estimate. -/
@[expose] def section5_placement_transport_statement : Prop :=
  ∀ (n : ℕ) (R₀ ε : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (B D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
        (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
  (∀ i, Section3.section3Graph a Q ε R₀ h i ⊆ frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
  (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) x +
        (a + (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ''
        (B i : Set (EuclideanSpace ℝ (Fin n))))

end PaperFormalization.Internal

end
