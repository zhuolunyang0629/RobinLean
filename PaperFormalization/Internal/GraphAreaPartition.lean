module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# Partitions adapted to the C¹ graph area formula

Strict differentiability gives neighborhoods where the graph approximates a
linear graph. Continuity of the positive area factor gives a simultaneous
multiplicative comparison. A countable subcover and disjointification produce
measurable pieces for every measurable subset of the open parameter domain.
-/

set_option autoImplicit false

public section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff Function
namespace PaperFormalization.Internal

/-- The exact scalar graph area factor, defined using the ambient derivative. -/
@[expose] noncomputable def graphAreaJacobian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ) (t : E) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ φ t‖ ^ 2)

theorem one_le_graphAreaJacobian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ) (t : E) :
    1 ≤ graphAreaJacobian φ t := by
  dsimp [graphAreaJacobian]
  exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖fderiv ℝ φ t‖])

theorem continuousOn_graphAreaJacobian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {U : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (graphAreaJacobian φ) U := by
  exact (continuousOn_const.add
    ((hφ.continuousOn_fderiv_of_isOpen hU le_rfl).norm.pow 2)).sqrt

theorem exists_partition_graphArea {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} {U A : Set E} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (P : ℕ → Set E) (x : ℕ → E),
      (∀ k, MeasurableSet (P k)) ∧ Pairwise (Disjoint on P) ∧ (⋃ k, P k) = A ∧
      (∀ k, P k ⊆ U) ∧
      (∀ k, ApproximatesLinearOn φ (fderiv ℝ φ (x k)) (P k) δ) ∧
      ∀ k t, t ∈ P k →
        graphAreaJacobian φ (x k) ≤ (1 + (δ : ℝ)) * graphAreaJacobian φ t ∧
        graphAreaJacobian φ t ≤ (1 + (δ : ℝ)) * graphAreaJacobian φ (x k) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨fun _ => ∅, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ => MeasurableSet.empty
    · exact fun _ _ _ => disjoint_bot_left
    · simp
    · exact fun _ => empty_subset _
    · exact fun _ => approximatesLinearOn_empty _ _ _
    · simp
  have hlocal : ∀ x : U, ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ V ⊆ U ∧
      ApproximatesLinearOn φ (fderiv ℝ φ x) V δ ∧
      ∀ t ∈ V, graphAreaJacobian φ x ≤ (1 + (δ : ℝ)) * graphAreaJacobian φ t ∧
        graphAreaJacobian φ t ≤ (1 + (δ : ℝ)) * graphAreaJacobian φ x := by
    intro x
    have hn := hU.mem_nhds x.2
    obtain ⟨S, hS, happrox⟩ :=
      ((hφ.contDiffAt hn).hasStrictFDerivAt (by norm_num)).approximates_deriv_on_nhds
        (Or.inr hδ)
    have hJ := (continuousOn_graphAreaJacobian hU hφ).continuousAt hn
    have hevent : ∀ᶠ t in 𝓝 (x : E),
        |graphAreaJacobian φ t - graphAreaJacobian φ x| < δ := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hJ) (δ : ℝ) hδ
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hS hn) hevent)
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr,
      fun t ht => (hrsub ht).1.2,
      happrox.mono_set (fun t ht => (hrsub ht).1.1), ?_⟩
    intro t ht
    have hs : |graphAreaJacobian φ t - graphAreaJacobian φ x| < (δ : ℝ) :=
      (hrsub ht).2
    have hsmall := abs_lt.mp hs
    have hx1 := one_le_graphAreaJacobian φ x
    have ht1 := one_le_graphAreaJacobian φ t
    constructor
    · calc
        graphAreaJacobian φ x ≤ graphAreaJacobian φ t + (δ : ℝ) := by
          linarith only [hsmall.1]
        _ ≤ graphAreaJacobian φ t + (δ : ℝ) * graphAreaJacobian φ t := by
          apply add_le_add le_rfl
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (a := (δ : ℝ)) ht1 δ.2
        _ = (1 + (δ : ℝ)) * graphAreaJacobian φ t := by ring
    · calc
        graphAreaJacobian φ t ≤ graphAreaJacobian φ x + (δ : ℝ) := by
          linarith only [hsmall.2]
        _ ≤ graphAreaJacobian φ x + (δ : ℝ) * graphAreaJacobian φ x := by
          apply add_le_add le_rfl
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (a := (δ : ℝ)) hx1 δ.2
        _ = (1 + (δ : ℝ)) * graphAreaJacobian φ x := by ring
  choose V hV using hlocal
  obtain ⟨T, hTcount, hTcover⟩ := isOpen_iUnion_countable V (fun x => (hV x).1)
  have hcover : U ⊆ ⋃ x ∈ T, V x := by
    rw [hTcover]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hcover (hAU hx))
    exact ⟨y, hy⟩
  let : Encodable T := hTcount.toEncodable
  have : Nonempty T := hTne.to_subtype
  let q : ℕ → T := fun k => (Encodable.decode k).getD (Classical.choice (inferInstance : Nonempty T))
  have hq : Function.Surjective q := Encodable.surjective_decode_getD _ _
  let B : ℕ → Set E := fun k => V (q k)
  have hBcover : U ⊆ ⋃ k, B k := by
    intro t ht
    obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hcover ht)
    obtain ⟨k, hk⟩ := hq ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨k, by simpa [B, hk] using htx⟩
  refine ⟨fun k => A ∩ disjointed B k, fun k => q k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact hA.inter (MeasurableSet.disjointed (fun j => (hV (q j)).1.measurableSet) k)
  · exact pairwise_disjoint_mono (disjoint_disjointed B) (fun _ => inter_subset_right)
  · rw [← inter_iUnion, iUnion_disjointed]
    exact inter_eq_self_of_subset_left (hAU.trans hBcover)
  · intro k t ht
    exact hAU ht.1
  · intro k
    exact (hV (q k)).2.2.2.1.mono_set
      (fun t ht => disjointed_subset B k ht.2)
  · intro k t ht
    exact (hV (q k)).2.2.2.2 t (disjointed_subset B k ht.2)

end PaperFormalization.Internal
