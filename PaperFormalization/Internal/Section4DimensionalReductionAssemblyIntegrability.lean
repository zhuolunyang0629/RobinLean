module

public import PaperFormalization.Internal.Section4ReducedEquation

set_option autoImplicit false
@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization
open PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Conditional input (i) for the anchor data and canonical pullback gradient/averages. -/
def section4_integrability_i_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∀ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
    (fun i => (h i).val) g u →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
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
  let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
    (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, v t z
  let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
    (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, p t z
  let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
  let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
  let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
  ∀ᵐ t ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))),
    IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε)

/-- Conditional input (ii) for the anchor data and canonical pullback gradient/averages. -/
def section4_integrability_ii_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∀ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
    (fun i => (h i).val) g u →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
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
  let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
    (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, v t z
  let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
    (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, p t z
  let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
  let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
  let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
  MemLp F 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))))

/-- Conditional input (iii) for the anchor data and canonical pullback gradient/averages. -/
def section4_integrability_iii_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∀ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
    (fun i => (h i).val) g u →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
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
  let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
    (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, v t z
  let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
    (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, p t z
  let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
  let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
  let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
  LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume

end PaperFormalization.Internal

end
