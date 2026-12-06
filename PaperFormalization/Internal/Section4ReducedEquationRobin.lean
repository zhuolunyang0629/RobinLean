module

public import PaperFormalization.Internal.Section4ReducedEquationBoundary
public import PaperFormalization.Frozen.Section3LocalRobinSolution
import Mathlib.Tactic.Ring

/-! # Section 4: robin

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_boundary_algebra (γ b s₀ s₁ tr₀ tr₁ g₀ g₁ : ℝ) :
    2 * γ⁻¹ * b + γ⁻¹ * (s₀ * tr₀ + s₁ * tr₁ - 2 * b) +
      (-γ⁻¹ * s₀ * g₀ - γ⁻¹ * s₁ * g₁) =
    γ⁻¹ * (s₀ * (tr₀ - g₀)) + γ⁻¹ * (s₁ * (tr₁ - g₁)) := by ring

theorem section4Reduced_robin_boundary_equation
    {n : ℕ} (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (γ : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      PaperFormalization.Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(PaperFormalization.Sobolev.h1_subspace W))
    (hu : PaperFormalization.Section3.section3_is_local_robin_solution n hn W hb hl
      a Q ε R γ (fun i => (h i).val) g u)
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
      Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
    let T := PaperFormalization.Section2.boundary_trace n hn W hb hl
    let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
      (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
    let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
    let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
    ∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball 0 R →
      Integrable (fun x => (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (u.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
        (volume.restrict (Metric.ball 0 R)) ∧
      (∫ x, (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      (∫ t in Metric.ball 0 R, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t) = 0 := by
  dsimp only
  intro ψ hψ _hcψ hsψ
  let T := PaperFormalization.Section2.boundary_trace n hn W hb hl
  let tr := fun (i : Fin 2) t => T u (a + Q.symm (WithLp.toLp 2
    (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  let s := fun (i : Fin 2) t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let H := fun (i : Fin 2) t => s i t * (tr i t - g i t) * ψ t
  have htest := hu (fun x => ψ (Q (x - a)).fst)
    (section4Reduced_test_smooth a Q hψ) (section4Reduced_test_wall a Q hsψ)
  have hface := fun i => section4Reduced_boundary_transfer a Q ε R c₁ c₂ hε hc₁ h hgeom
    (W : Set (EuclideanSpace ℝ (Fin n))) hW (T u) g ψ i
  have hInt (i : Fin 2) : Integrable (H i) (volume.restrict (Metric.ball 0 R)) :=
    (hface i).1.mp (htest.2.1 i)
  have hEq : (fun t => (2 * γ⁻¹ * b t +
      γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) +
      (-γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t)) * ψ t) =
      (fun t => γ⁻¹ * H 0 t + γ⁻¹ * H 1 t) := by
    funext t
    rw [section4Reduced_boundary_algebra]
    dsimp [H]
    ring
  refine ⟨htest.1, ?_, ?_⟩
  · change Integrable (fun t => (2 * γ⁻¹ * b t +
      γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) +
      (-γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t)) * ψ t) _
    rw [hEq]
    exact ((hInt 0).const_mul γ⁻¹).add ((hInt 1).const_mul γ⁻¹)
  · change (∫ x, (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      (∫ t in Metric.ball 0 R, (2 * γ⁻¹ * b t +
      γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) +
      (-γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t)) * ψ t) = 0
    rw [hEq, integral_add ((hInt 0).const_mul _) ((hInt 1).const_mul _)]
    simp only [integral_const_mul]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 2)))
      (s₂ := Finset.univ) rfl (fun i _ =>
        congrArg (fun r : ℝ => γ⁻¹ * r) (hface i).2.symm)
    have heq := (congrArg (fun r : ℝ =>
      (∫ x, (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) + r) hsum).trans htest.2.2
    simpa only [Fin.sum_univ_two, H, s, tr] using heq

end PaperFormalization.Internal

end
