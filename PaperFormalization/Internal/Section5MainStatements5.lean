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
public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5MainStatements3
public import PaperFormalization.Internal.Section5UHStatementsFinal
public import PaperFormalization.Internal.Section5UHStatementsFinalInside

/-! # Theorems 1.1 / 1.5: statements of the intermediate steps (part 5)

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

/-- Thin-regime setup (`ε < R₀/4`, `ε ≤ R₀²/16`), `sup_{∂Ω}|f| = 1`: Lemma 5.6 (package), Lemma 5.5
(general clause, `γ₀ := γ`: `vPlus`, inclusion gradient), the Section 2 inclusion-regularity theorem (continuous
inclusion representative), the face datum and the affine coefficients give a local Robin solution `w` on the gap chart with normalized datum `g`, its `C¹`
representative `V = vPlus − affine`, the bounds the iteration needs, and (symmetric add-on, via the reflection
symmetries and the face sidedness of the face datum) even graphs and an odd `V`. -/
def main_thin_setup_statement : Prop :=
  section5_physical_reduction_statement → section5_uniform_holder_statement →
  section2_inclusion_holder_statement →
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
  ∀ (γ : ℝ) (hγ : 0 < γ) (θ : ℝ≥0), 0 < θ → θ < 1 →
  ∃ (β : ℝ≥0) (C₆ K : ℝ), 0 < β ∧ β ≤ σ ∧ 0 ≤ C₆ ∧ 0 ≤ K ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (ε : ℝ) (hε : 0 < ε) (hε_small : ε < R₀ / 4) (hthin : ε ≤ R₀ ^ 2 / 16)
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
  Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = 1 →
  ∃ vPlus : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 vPlus U ∧
    vPlus =ᵐ[volume.restrict U] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ∧
  ∃ (w : ↥(Sobolev.h1_subspace W)) (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (A bN : ℝ) (bT : EuclideanSpace ℝ (Fin (n - 1))),
    Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w ∧
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) ∧
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) ∧
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      vPlus x = V x + (A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd)) ∧
    ‖bT‖ ≤ K ∧ |bN| ≤ K ∧
    (∀ i, g i 0 = 0) ∧
    (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal K) ∧
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |g i t - g i t'| ≤ K * ‖t - t'‖) ∧
    l56_package n hn R₀ μ γ ε β C₆ hμ hγ hε a Q h W w k ∧
    (∀ j : Fin (n - 1),
      let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
        a + Q.symm (WithLp.toLp 2
          ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
      (∀ x, x ∈ U ↔ refl x ∈ U) →
      (∀ᵐ x ∂volume.restrict U, u.val.fst.fst (refl x) = -u.val.fst.fst x) →
      (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        u.val.snd.fst (refl x) = -u.val.snd.fst x) →
      (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
        (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), V (refl x) = -V x))

/-- Weighted reduction step. From the Lemma 5.6 package and a gradient bound `|∇V| ≤ K q^{-s}` on `Ω_{R₀/2}`: the
reduced function restricted to `ball 0 (R₀/2)`, μ-divided (`ε/μ`, `μγ`), with weighted bounds for `F`
(σ', s) and `G̃₁` (σ' − 1, s) and the pointwise `G̃₂` bound (μ-divided). Generalizes
`reduced_data_bounds_statement` (s = 1/2) to `0 ≤ s ≤ 1/2` and to the Lemma 5.6 data; reuses the
`section5_rd_*` lemmas. Input-free. -/
def main_reduced_weighted_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1), 0 < c₁ → (∀ i, 0 ≤ M i) →
  ∀ (σ' s : ℝ), 0 < σ' → σ' ≤ σ → 0 ≤ s → s ≤ 1 / 2 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (k : Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε),
  0 ≤ C₆ → 0 ≤ K → ε ≤ R₀ ^ 2 / 16 →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR₀ μ hμ σ hσ hσ1 h →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ →
  ∀ (w : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ),
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
    ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s)) →
  l56_package n hn R₀ μ γ ε β C₆ hμ hγ hε a Q h W w k →
  let B' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) := ⟨Metric.ball 0 (R₀ / 2), Metric.isOpen_ball⟩
  ∃ (vb : ↥(Sobolev.h1_subspace B')) (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 (R₀ / 2))]
      (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))) ∧
    section5_is_reduced_solution B' (ε / μ) 1 (μ * γ) (div_pos hε hμ) zero_lt_one (mul_pos hμ hγ) vb F
      (fun t => G₁ t + G₂ t) ∧
    MemLp F 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    MemLp G₁ 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    MemLp G₂ 2 (volume.restrict (Metric.ball 0 (R₀ / 2))) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) σ' s (Metric.ball 0 (R₀ / 2)) F ≤
      ENNReal.ofReal (C * C₆ * (K + 1)) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s (Metric.ball 0 (R₀ / 2)) G₁ ≤
      ENNReal.ofReal (C * C₆ * (K + 1)) ∧
    (μ * γ ≠ 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
      |G₂ t| ≤ μ⁻¹ * C₆ * ‖t‖ ^ (1 + (β : ℝ))) ∧
    (μ * γ = 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)),
      |G₂ t| ≤ μ⁻¹ * C₆ * (1 / k 0 + 1 / k 1) * ‖t‖)

/-- Patch estimate with a general profile: `patch_l2_from_sphere_decay_statement` with a general monotone radial profile `Φ` in place of
`A (ε + ρ²)^{β/2}` (needed for the critical `ρ (1 + κ log(R₀/ρ))` profile). Input-free. -/
def patch_l2_from_profile_statement : Prop :=
  ∀ (n : ℕ) (hd : 1 ≤ n - 1) (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ≥0), β ≤ 1 →
  ∀ (ε L c₀ : ℝ) (Φ : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  0 < ε → ε ≤ R ^ 2 / 16 → 0 ≤ L → Section3.section3_graph_geometry R c₁ c₂ h →
  (∀ ρ, 0 ≤ Φ ρ) → MonotoneOn Φ (Set.Ioo 0 (R / 4)) →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + h 0 t - h 1 t
  let X : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n) := fun t z =>
    a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + δ t * (z + ε) / (2 * ε)))
  ContinuousOn V (Section3.section3GapSet Set.univ a Q ε R h 0 R) →
  ContinuousOn v (Metric.ball 0 (R / 4)) →
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4), ∀ z ∈ Set.Ioo (-ε) ε,
    |V (X t z) - v t| ≤ L * (ε + ‖t‖ ^ 2) ^ ((β : ℝ) / 2)) →
  (∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
    eLpNorm (fun t => v t - c₀) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤ ENNReal.ofReal (Φ ρ)) →
  ∀ x₀ ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (R / 16),
    let ξ := (Q (x₀ - a)).fst
    let r := Section3.section3Scale ε ξ
    Section3.section3AverageL2 (Section3.section3GapSet Set.univ a Q ε R h ξ (2 * r)) (fun x => V x - c₀) ≤
      ENNReal.ofReal (C * (Φ (‖ξ‖ + 2 * r) + L * r ^ (β : ℝ)))

end PaperFormalization.Internal

end
