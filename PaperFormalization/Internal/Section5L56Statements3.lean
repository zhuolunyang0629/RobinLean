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
public import PaperFormalization.Internal.Section5UHStatementsFinalInside

/-! # Lemma 5.6: statements of the intermediate steps (part 3)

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

/-- Type of the theorem `Internal.section5_uh_final_inclusion_rep` (the continuous inclusion
representative from Lemma 5.5), with its pre-colon binders turned into `∀`. -/
def section5_l56_inclusion_rep_statement : Prop :=
  ∀ (hTi : section2_inclusion_holder_statement)
    (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0) (hβ : 0 < β) (hβσ : β ≤ σ) (hσ_lt : σ < 1)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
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
    ∃ CI : ℝ, 0 < CI ∧
    ∀ (R₀ : ℝ) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
      (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
      (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
      (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
    ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
    ∀ (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
    f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) →
    ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    ∃ vM : EuclideanSpace ℝ (Fin n) → ℝ,
      vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))),
        |vM x| ≤ (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal) ∧
      ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
        ENNReal.ofReal (CI / k i * (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal)

/-- The explicit Section 4 conclusion block for a local Robin solution `u` with datum `g` on the gap `W`
(the text of `section5_dimensional_reduction_explicit_statement` after its local-Robin premise, with the
`let C` of that statement made a parameter). -/
def section5_l56_s4_block (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R γ μ C : ℝ) (h : Fin 2 → Section4.section4C2Graph (n - 1) R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)) : Prop :=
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

/-- The physical Lemma 5.6 conclusion from `let δ` on (the text of the physical Lemma 5.6 statement after the local-Robin conjunct), with
the let-bound `gNew` and the constant `C` made parameters. -/
def section5_l56_tail (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R₀ γ μ C : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (β : ℝ≥0)
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀) (k : Fin 2 → ℝ)
    (g gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W)) : Prop :=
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
    let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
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
      section5_is_reduced_solution ball ε μ γ hε hμ hγ vbar F (fun t => Gtilde₁ t + Gtilde₂ t) ∧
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
        (μ * γ ≠ 1 → Gtilde₂ t = G₂ t) ∧
        (μ * γ = 1 → Gtilde₂ t = -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)) ∧
        Gtilde₁ t = G₁ t + G₂ t - Gtilde₂ t ∧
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
