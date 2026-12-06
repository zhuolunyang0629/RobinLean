module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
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
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Connected.Basic

/-! # Section 8 statements: helper definitions

The seven helper definitions (face pullback, face-bonding class, variable local solution, face trace, abstract centre gradient, weighted reduced input, variable Lemma 5.6 package).

Namespace `PaperFormalization.Internal.A52` (opened by the modules that prove these statements). Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal.A52

/-! ## Helper definitions (Internal; used only by proofs) -/

/-- Face pullback of the ambient bonding functions to the gap chart (tangential coordinate `t`):
`Γᵢ(t) = γᵢ(a + Q⁻¹(t, ±ε/2 + hᵢ t))` — the value of `γᵢ` at the face point of `∂Dᵢ` above `t`. -/
noncomputable def s8FacePull (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
  fun i t => γ i (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))

/-- Quantitative face-bonding class on `ball 0 R`: values in `[γ₀, Λ]`, `C¹` with derivative bounded by `Λ`
and `Λ`-Lipschitz derivative (the `C¹,¹` content of `γᵢ ∈ C¹,¹(∂Dᵢ)` read in the chart). -/
def s8FaceBonding {d : ℕ} (R γ₀ Λ : ℝ) (Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : Fin 2,
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, γ₀ ≤ Γ i t ∧ Γ i t ≤ Λ) ∧
    ContDiffOn ℝ 1 (Γ i) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (Γ i) t‖ ≤ Λ) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖fderiv ℝ (Γ i) t - fderiv ℝ (Γ i) t'‖ ≤ Λ * ‖t - t'‖)

/-- Local weak Robin solution on the gap with face coefficients `Γᵢ(t)` (variable analogue of the frozen
`Section3.section3_is_local_robin_solution`: `γ⁻¹ * ∫ (T u − gᵢ) ψ` becomes `∫ Γᵢ(t)⁻¹ * ((T u − gᵢ) ψ)`). -/
def s8LocalSol (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)) : Prop :=
  let T := Section2.boundary_trace n hn W hb hl
  let faceMeasure := fun i : Fin 2 =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Section3.section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ ψ →
    (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
    Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ i : Fin 2, Integrable
      (fun x => (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)) (faceMeasure i)) ∧
    (∫ x, (fderiv ℝ ψ x) (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
    ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x)
      ∂faceMeasure i = 0

/-- Trace of a gap function at the face point of face `i` above `t`. -/
noncomputable def s8FaceTrace (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)) (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  Section2.boundary_trace n hn W hb hl u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))

/-- Abstract centre-gradient property (the conclusion shape of Theorem 3.1 at a centre, `s3_centre_gradient_statement`): the
Theorem-3.1 interface the iteration consumes, with the constants fixed. -/
def s8CentreGradient (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (K C₁ C₂ : ℝ) : Prop :=
  ∀ x₀ ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (R / 16), ∀ (c m : ℝ), 0 ≤ m →
    let ξ := (Q (x₀ - a)).fst
    let r := Section3.section3Scale ε ξ
    let N₂ := Section3.section3GapSet Set.univ a Q ε R h ξ (2 * r)
    Section3.section3AverageL2 N₂ (fun x => V x - c) ≤ ENNReal.ofReal m →
    (c = 0 → ‖fderiv ℝ V x₀‖ ≤ C₁ * (m / r + K)) ∧
    ((∀ x ∈ N₂, |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ K) →
      ‖fderiv ℝ V x₀‖ ≤ C₂ * (m / r + K))

/-- Weighted reduced input (output shape of the weighted producers, generalised by a tangential shift `ℓ`): on `ball 0 (R₀/2)`
the fibre average of `V` minus `ℓ` solves the μ-divided reduced equation `(ε/μ, 1, μγ̄)` with forcing `F, G` whose
weighted norms at `(σ', s)` and `(σ' − 1, s)` are at most `X`. -/
def s8WeightedInput (n : ℕ) (μ R₀ γbar ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε)
    (σ' s X : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) : Prop :=
  let B' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 (R₀ / 2), Metric.isOpen_ball⟩
  ∃ (hγ : 0 < γbar) (vb : ↥(Sobolev.h1_subspace B'))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 (R₀ / 2))]
      (fun t => (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) - ℓ t) ∧
    section5_is_reduced_solution B' (ε / μ) 1 (μ * γbar) (div_pos hε hμ) zero_lt_one (mul_pos hμ hγ) vb F G ∧
    MemLp F 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    MemLp G 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) σ' s (Metric.ball 0 (R₀ / 2)) F ≤ ENNReal.ofReal X ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R₀ / 2)) G ≤ ENNReal.ofReal X

/-- Variable Lemma 5.6 package (`l56_package` with `γ := γ̄ = 2/(Γ₀(0)⁻¹ + Γ₁(0)⁻¹)`): the reduced equation for
the fibre average `vbar` of the subtracted local solution `w` has forcing `F, G̃₁ + G̃₂ + extra`, where
`extra = (Γ₀(t)⁻¹ − Γ₀(0)⁻¹ + Γ₁(t)⁻¹ − Γ₁(0)⁻¹)·vbar` is the extra term; `F, G̃₁, G̃₂` obey the
`l56_package` bounds, the critical first-order constant being the parameter `κ₂`. -/
def s8Pkg (n : ℕ) (hn : 2 ≤ n) (R₀ μ γbar ε : ℝ) (β : ℝ≥0) (C κ₂ : ℝ)
    (hμ : 0 < μ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (w : ↥(Sobolev.h1_subspace W)) (Γ : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) : Prop :=
  γbar = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) ∧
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
  ∃ (hγ : 0 < γbar) (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (Gtilde₁ Gtilde₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    MemLp F 2 (volume.restrict (Metric.ball 0 R₀)) ∧
    LocallyIntegrableOn Gtilde₁ (Metric.ball 0 R₀) volume ∧
    LocallyIntegrableOn Gtilde₂ (Metric.ball 0 R₀) volume ∧
    section5_is_reduced_solution ball ε μ γbar hε hμ hγ vbar F
      (fun t => Gtilde₁ t + Gtilde₂ t +
        ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * vbar.val.fst t) ∧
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
      (μ * γbar ≠ 1 → |Gtilde₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * γbar = 1 → |Gtilde₂ t| ≤ κ₂ * ‖t‖))

end PaperFormalization.Internal.A52

end
