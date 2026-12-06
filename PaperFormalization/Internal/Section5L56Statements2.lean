module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section4BoundsGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic

/-! # Lemma 5.6: statements of the intermediate steps (part 2)

Proof-free statements of the intermediate steps of the proof of Lemma 5.6. The forcing-package and
reduction statements carry the premise `(∀ i, 0 < k i) →`. Definitions only; nothing here asserts any
statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The frozen normalized Lemma 5.6 type (`Frozen/Section5NormalizedReduction.lean`). -/
def section5_normalized_reduction_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (R₀ k₀ c₁ : ℝ) (hR₀ : 0 < R₀)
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
  ∀ (γ : ℝ) (hγ : 0 < γ),
  ∃ β : ℝ≥0, 0 < β ∧ β ≤ σ ∧
  ∀ (Aφ : ℝ), 0 ≤ Aφ → ∃ C : ℝ, 0 < C ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ 1 zero_lt_one σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε)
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
  Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal Aφ →
  let Vminus : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let phase := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩
  let um : ↥(Sobolev.h1_subspace Vminus) := ⟨u.val.snd, u.property.2⟩
  let Tminus := Section2.boundary_trace n hn Vminus phase.2.1 phase.2.2
  ∃ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
    (∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R₀) ∧
      Section3.section3HolderNorm β (Metric.ball 0 R₀) (g i) < ⊤ ∧
      Section3.section3HolderSeminorm β (Metric.ball 0 R₀) (fderiv ℝ (g i)) < ⊤) ∧
    (∀ i, ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i)),
      g i (Q (x - a)).fst = Tminus um x) ∧
    let coeff := section5AffineCoefficients ε 1 γ hε zero_lt_one hγ g hg
    let A := coeff.1
    let bTang := coeff.2.1
    let bNormal := coeff.2.2
    let gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => g i t - A - inner ℝ bTang t -
      bNormal * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then -inner ℝ bTang (gradient (h i).val t) + bNormal
        else inner ℝ bTang (gradient (h i).val t) - bNormal) /
        Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))
    ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ∧
    ∃ w : ↥(Sobolev.h1_subspace W),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w.val.fst x = u.val.fst.fst x -
          (A + inner ℝ bTang (Q (x - a)).fst + bNormal * (Q (x - a)).snd)) ∧
      Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ
        (fun i => (h i).val) gNew w ∧
    let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
    let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
      ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
    let vFlat : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w.val.fst (X y)
    ∃ (Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R₀ ∧ |(Q y).snd| < ε} ∧
    ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp vFlat 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
      MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y vFlat DV ∧
    let ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
    ∃ vbar : ↥(Sobolev.h1_subspace ball),
    let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => vFlat (Q.symm (WithLp.toLp 2 (t, z)))
    let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
    let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
    let c : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z =>
      (-2 * ε) • gradient (h 1).val t - (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)
    let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - ‖t‖ ^ 2
    let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
    let T := Section2.boundary_trace n hn W hb hl
    let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T w
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
    ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G₁ G₂ Gtilde₁ Gtilde₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      MemLp F 2 (volume.restrict (Metric.ball 0 R₀)) ∧
      MemLp G₁ 2 (volume.restrict (Metric.ball 0 R₀)) ∧
      LocallyIntegrableOn G₂ (Metric.ball 0 R₀) volume ∧
      LocallyIntegrableOn Gtilde₁ (Metric.ball 0 R₀) volume ∧
      LocallyIntegrableOn Gtilde₂ (Metric.ball 0 R₀) volume ∧
      section5_is_reduced_solution ball ε 1 γ hε zero_lt_one hγ vbar F (fun t => Gtilde₁ t + Gtilde₂ t) ∧
      (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀),
        IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
        IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
        IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
        IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) ∧
        vbar.val.fst t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
        vbar.val.snd t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
        F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • vbar.val.snd t ∧
        G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * vbar.val.fst t) ∧
        G₂ t = -γ⁻¹ * s 0 t * gNew 0 t - γ⁻¹ * s 1 t * gNew 1 t ∧
        (γ ≠ 1 → Gtilde₂ t = G₂ t) ∧
        (γ = 1 → Gtilde₂ t = -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)) ∧
        Gtilde₁ t = G₁ t + G₂ t - Gtilde₂ t ∧
        ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
            ENNReal.ofReal |e t| * ENNReal.ofReal ‖vbar.val.snd t‖) ∧
        ENNReal.ofReal |Gtilde₁ t| ≤ ENNReal.ofReal C *
          (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
            ENNReal.ofReal (‖t‖ ^ 2 * |vbar.val.fst t|) + ENNReal.ofReal (‖t‖ ^ 2)) ∧
        (γ ≠ 1 → |Gtilde₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
        (γ = 1 → |Gtilde₂ t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖))

/-- The local Robin predicate depends on the face datum only through its values on `ball 0 R`. -/
def section5_l56_local_robin_congr_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R γ : ℝ) (h g g' : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, g i t = g' i t) →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g' u

/-- Upper collar: at every point of a face lying on the frontier of a translate of a C²,σ-charted open
set, a fixed unit direction enters the translate, uniformly on a neighbourhood. -/
def section5_l56_face_collar_statement : Prop :=
  ∀ (n : ℕ) (σ : ℝ≥0) (B : Set (EuclideanSpace ℝ (Fin n))) (a v : EuclideanSpace ℝ (Fin n)),
  IsOpen B →
  (∀ x ∈ frontier B,
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ q.val y < z)) →
  ∀ (R : ℝ) (p : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)),
  ContinuousOn p (Metric.ball 0 R) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    p t ∈ frontier ((fun x => a + x + v) '' B)) →
  ∀ t₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
  ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
    Metric.ball t₀ ρ ⊆ Metric.ball 0 R ∧
    ∀ t ∈ Metric.ball t₀ ρ, ∀ s : ℝ, 0 < s → s < ρ → p t + s • ν ∈ (fun x => a + x + v) '' B

/-- A bounded, uniformly β-Hölder derivative field on `D` extends to `closure D` with the same bounds. -/
def section5_l56_derivative_extension_statement : Prop :=
  ∀ (n : ℕ) (β : ℝ≥0) (D : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (L : ℝ),
  0 < β → 0 ≤ L →
  Section3.section3SupNorm D Φ + Section3.section3HolderSeminorm β D Φ ≤ ENNReal.ofReal L →
  ∃ Ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
    (∀ x ∈ D, Ψ x = Φ x) ∧
    (∀ x ∈ closure D, ‖Ψ x‖ ≤ L) ∧
    (∀ x ∈ closure D, ∀ y ∈ closure D, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖ ^ (β : ℝ))

end PaperFormalization.Internal

end
