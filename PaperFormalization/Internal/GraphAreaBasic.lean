module

public import PaperFormalization.Internal.HausdorffLipschitz
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Tactic.Ring
/-!
# Comparing a graph with its linear approximation

Graph parametrizations expand horizontal distances. A scalar linear-approximation
error δ therefore gives graph-to-graph Lipschitz bounds `1 + δ` in both directions.
These elementary bounds require no differentiability or measurability of the graph.
-/

set_option autoImplicit false

public section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace PaperFormalization.Internal

/-- A scalar graph with horizontal coordinates in a fixed orthonormal frame. -/
@[expose] noncomputable def graphAreaParam {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ) (φ : E → ℝ) : E → F :=
  fun t => a + Q.symm (WithLp.toLp 2 (t, c + φ t))

theorem graphAreaParam_norm_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ) (φ : E → ℝ) (x y : E) :
    ‖graphAreaParam a Q c φ x - graphAreaParam a Q c φ y‖ =
      ‖WithLp.toLp 2 (x - y, φ x - φ y)‖ := by
  simp only [graphAreaParam, add_sub_add_left_eq_sub, ← map_sub, ← WithLp.toLp_sub,
    Prod.mk_sub_mk, add_sub_add_left_eq_sub, Q.symm.norm_map]

theorem graphAreaParam_expansive {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ) (φ : E → ℝ) (x y : E) :
    ‖x - y‖ ≤ ‖graphAreaParam a Q c φ x - graphAreaParam a Q c φ y‖ := by
  rw [graphAreaParam_norm_sub]
  exact WithLp.norm_fst_le _ (WithLp.toLp 2 (x - y, φ x - φ y))

theorem graphAreaParam_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ) (φ : E → ℝ) :
    Function.Injective (graphAreaParam a Q c φ) := by
  intro x y h
  have := graphAreaParam_expansive a Q c φ x y
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))

theorem euclideanHausdorffMeasure_image_le_of_norm_sub_le
    {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) {K : ℝ≥0} {s : Set E} {f : E → F} {g : E → G}
    (hg : Function.Injective g)
    (hfg : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ K * ‖g x - g y‖) :
    (euclideanHausdorffMeasure d : Measure F) (f '' s) ≤
      (K : ℝ≥0∞) ^ d * (euclideanHausdorffMeasure d : Measure G) (g '' s) := by
  classical
  let h : G → F := fun z => f (Function.invFun g z)
  have hh : LipschitzOnWith K h (g '' s) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [h, Function.leftInverse_invFun hg x, Function.leftInverse_invFun hg y]
      using hfg x hx y hy
  have him : h '' (g '' s) = f '' s := by
    rw [Set.image_image]
    congr 1
    funext x
    exact congrArg f (Function.leftInverse_invFun hg x)
  rw [← him]
  exact euclideanHausdorffMeasure_image_le_of_lipschitzOnWith d hh

private theorem norm_le_mul_of_sub_le {F : Type*} [NormedAddCommGroup F]
    (u v : F) {r δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖u - v‖ ≤ δ * r) (hr : r ≤ ‖v‖) : ‖u‖ ≤ (1 + δ) * ‖v‖ := by
  calc
    ‖u‖ = ‖v + (u - v)‖ := by congr 1; abel
    _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
    _ ≤ ‖v‖ + δ * ‖v‖ := add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left hr hδ))
    _ = (1 + δ) * ‖v‖ := by ring

-- Compare two graph functions with the same horizontal coordinates.
theorem graphAreaParam_norm_sub_le_of_approximatesLinearOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ)
    {φ : E → ℝ} {w : E →L[ℝ] ℝ} {s : Set E} {δ : ℝ≥0}
    (hφ : ApproximatesLinearOn φ w s δ) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖graphAreaParam a Q c φ x - graphAreaParam a Q c φ y‖ ≤
      (1 + δ) * ‖graphAreaParam a Q c w x - graphAreaParam a Q c w y‖ ∧
    ‖graphAreaParam a Q c w x - graphAreaParam a Q c w y‖ ≤
      (1 + δ) * ‖graphAreaParam a Q c φ x - graphAreaParam a Q c φ y‖ := by
  let u := WithLp.toLp 2 (x - y, φ x - φ y)
  let v := WithLp.toLp 2 (x - y, w x - w y)
  have huv : ‖u - v‖ ≤ δ * ‖x - y‖ := by
    simpa [u, v, ← WithLp.toLp_sub, ← map_sub, WithLp.norm_toLp_snd,
      sub_sub_sub_cancel_left] using hφ x hx y hy
  have hfstU : ‖x - y‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u
  have hfstV : ‖x - y‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v
  rw [graphAreaParam_norm_sub, graphAreaParam_norm_sub]
  exact ⟨norm_le_mul_of_sub_le u v δ.2 huv hfstV,
    norm_le_mul_of_sub_le v u δ.2 (by rwa [norm_sub_rev]) hfstU⟩

end PaperFormalization.Internal
