module

public import PaperFormalization.Internal.Section4ReducedEquationRobin
public import PaperFormalization.Internal.Section4ReducedEquationPullback
public import PaperFormalization.Internal.Section4ReducedEquationAverage
public import PaperFormalization.Internal.Section4ReducedEquationVolume
public import PaperFormalization.Frozen.Section4C2HolderNorm

/-! # Section 4: the reduced weak equation

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4_reduced_equation
    (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ) (_hM : ∀ i, 0 ≤ M i)
    (R : ℝ) (hR : 0 < R) (σ : ℝ≥0) (_hσ : 0 < σ) (_hσ1 : σ < 1)
    (ε : ℝ) (hε : 0 < ε) (μ c₁ c₂ : ℝ) (_hμ : 0 < μ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (_hNorm : ∀ i, PaperFormalization.Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      PaperFormalization.Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(PaperFormalization.Sobolev.h1_subspace W))
    (hu : PaperFormalization.Section3.section3_is_local_robin_solution n hn W hb hl
      a Q ε R γ (fun i => (h i).val) g u) :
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
  let T := PaperFormalization.Section2.boundary_trace n hn W hb hl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
    (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, v t z
  let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
    (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, p t z
  let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
  let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
  let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
  (∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) +
    (∫ t, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) = 0) := by
  dsimp only
  let X := section4FlatteningAnchorX ε h a Q
  let DV := fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
  let b := fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε,
    u.val.fst (X (Q.symm (WithLp.toLp 2 (t,z))))
  have hWa : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorW a Q ε R h := hW
  have hDV := section4Reduced_pullback_memLp hn hε hR hc₁ hc₂ h hgeom a Q W hWa u
  intro ψ hψ hcψ hsψ
  have hRobin := section4Reduced_robin_boundary_equation hn W hb hl a Q hε hc₁ γ h
    hgeom hW g u hu b ψ hψ hcψ hsψ
  have hInt : IntegrableOn
      (fun x => (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (u.val.snd x))
      (section4FlatteningAnchorW a Q ε R h) := by
    rw [← hWa]
    exact hRobin.1
  have htrans := section4Reduced_transformed_volume hn hε hR hc₁ hc₂ h hgeom a Q
    u.val.snd ψ hψ hInt
  have havg := section4Reduced_average_volume hε Q DV hDV (h 0).val (h 1).val μ ψ htrans.1
  refine ⟨havg.1, hRobin.2.1, ?_⟩
  have hv := htrans.2.trans havg.2
  rw [← hWa] at hv
  exact (congrArg₂ (fun r s : ℝ => r + s) hv.symm (Eq.refl _)).trans hRobin.2.2

end PaperFormalization.Internal

end
