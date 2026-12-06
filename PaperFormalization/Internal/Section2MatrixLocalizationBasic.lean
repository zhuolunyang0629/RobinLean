module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, matrix Hölder estimate, localisation helpers: geometry of the collar shape `K` near `B(x₀,4r)`, integral transfer between
`K` and `W`, the product rule for gradients, and integrability bookkeeping. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_matrix_localization_K_sub {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {ρ : ℝ}
    {D : Set (𝔼 n)}
    (hWB : (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ = Metric.ball x₀ ρ \ closure D)
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D)) :
    (K : Set (𝔼 n)) ∩ Metric.ball x₀ ρ ⊆ W := by
  intro x hx
  have h : x ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ := by
    rw [hWB]
    exact ⟨hx.2, Set.disjoint_left.mp hKD hx.1⟩
  exact h.1

theorem section2_matrix_localization_W_sub {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {ρ : ℝ}
    {D : Set (𝔼 n)}
    (hWB : (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ = Metric.ball x₀ ρ \ closure D)
    (hBK : Metric.ball x₀ ρ \ closure D ⊆ (K : Set (𝔼 n))) :
    (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ ⊆ K := by
  rw [hWB]
  exact hBK

theorem section2_matrix_localization_frontier {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {ρ : ℝ}
    {D : Set (𝔼 n)}
    (hWB : (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ = Metric.ball x₀ ρ \ closure D)
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hDK : frontier D ∩ Metric.ball x₀ ρ ⊆ frontier (K : Set (𝔼 n))) :
    frontier D ∩ Metric.ball x₀ ρ ⊆ frontier (W : Set (𝔼 n)) := by
  intro x hx
  rw [W.isOpen.frontier_eq]
  refine ⟨?_, ?_⟩
  · have hxK : x ∈ closure (K : Set (𝔼 n)) := frontier_subset_closure (hDK hx)
    have h2 := Metric.isOpen_ball.inter_closure ⟨hx.2, hxK⟩
    refine closure_mono ?_ h2
    intro y hy
    exact section2_matrix_localization_K_sub hWB hKD ⟨hy.2, hy.1⟩
  · intro hxW
    have h : x ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ := ⟨hxW, hx.2⟩
    rw [hWB] at h
    exact h.2 (frontier_subset_closure hx.1)

/-- Integrals of functions vanishing off `S` agree on `K` and `W` when `K ∩ S = W ∩ S`. -/
theorem section2_matrix_localization_transfer {n : ℕ} {W K : 𝒪 n} {S : Set (𝔼 n)}
    (hKS : (K : Set (𝔼 n)) ∩ S ⊆ W) (hWS : (W : Set (𝔼 n)) ∩ S ⊆ K) (h : 𝔼 n → ℝ)
    (hh : ∀ x, x ∉ S → h x = 0) :
    ∫ x, h x ∂volume.restrict (K : Set (𝔼 n)) = ∫ x, h x ∂volume.restrict (W : Set (𝔼 n)) := by
  have h1 : ∫ x in (K : Set (𝔼 n)), h x = ∫ x in (K : Set (𝔼 n)), (W : Set (𝔼 n)).indicator h x :=
    setIntegral_congr_fun K.isOpen.measurableSet fun x hxK => by
      by_cases hxW : x ∈ (W : Set (𝔼 n))
      · rw [Set.indicator_of_mem hxW]
      · rw [Set.indicator_of_notMem hxW]
        exact hh x fun hxS => hxW (hKS ⟨hxK, hxS⟩)
  have h2 : ∫ x in (K : Set (𝔼 n)), (W : Set (𝔼 n)).indicator h x =
      ∫ x, (W : Set (𝔼 n)).indicator h x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK => by
      by_cases hxW : x ∈ (W : Set (𝔼 n))
      · rw [Set.indicator_of_mem hxW]
        exact hh x fun hxS => hxK (hWS ⟨hxW, hxS⟩)
      · exact Set.indicator_of_notMem hxW _
  rw [h1, h2, integral_indicator W.isOpen.measurableSet]

theorem section2_matrix_localization_gradient_mul {n : ℕ} {η ψ : 𝔼 n → ℝ} {x : 𝔼 n}
    (hη : DifferentiableAt ℝ η x) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun y => η y * ψ y) x = η x • gradient ψ x + ψ x • gradient η x := by
  show (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ (fun y => η y * ψ y) x) =
    η x • (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ ψ x) +
      ψ x • (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ η x)
  rw [fderiv_fun_mul hη hψ]
  simp

/-- Pointwise algebra behind the localisation identity. -/
theorem section2_matrix_localization_pt {n : ℕ} (e s a : ℝ) (G gη gψ : 𝔼 n) :
    inner ℝ (e • G + a • gη) gψ =
      inner ℝ G (e • gψ + s • gη) - inner ℝ G gη * s + inner ℝ (a • gη) gψ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A product of a compactly supported continuous function with a continuous one is bounded. -/
theorem section2_matrix_localization_bdd {n : ℕ} {f g : 𝔼 n → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfc : HasCompactSupport f) : ∃ M : ℝ, ∀ x, f x * g x ≤ M := by
  have hc : HasCompactSupport (fun x => f x * g x) := hfc.mul_right (f' := g)
  obtain ⟨M, hM⟩ := (hf.mul hg).bounded_above_of_compact_support hc
  exact ⟨M, fun x => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM x))⟩

theorem section2_matrix_localization_int_a {n : ℕ} {μ : Measure (𝔼 n)} [IsFiniteMeasure μ]
    {G : 𝔼 n → 𝔼 n} (hG : MemLp G 2 μ) {A : 𝔼 n → 𝔼 n} {b : 𝔼 n → ℝ}
    (hA : Continuous A) (hb : Continuous b) {M : ℝ} (hM : ∀ x, ‖A x‖ * ‖b x‖ ≤ M) :
    Integrable (fun x => inner ℝ (G x) (A x) * b x) μ := by
  refine Integrable.mono' ((hG.integrable one_le_two).norm.const_mul M)
    ((hG.aestronglyMeasurable.inner hA.aestronglyMeasurable).mul hb.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |inner ℝ (G x) (A x)| * |b x| ≤ ‖G x‖ * ‖A x‖ * ‖b x‖ := by
        rw [← Real.norm_eq_abs (b x)]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ M * ‖G x‖ := by
        rw [mul_assoc, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

theorem section2_matrix_localization_int_b {n : ℕ} {μ : Measure (𝔼 n)} [IsFiniteMeasure μ]
    {a : 𝔼 n → ℝ} (ha : MemLp a 2 μ) {A B : 𝔼 n → 𝔼 n}
    (hA : Continuous A) (hB : Continuous B) {M : ℝ} (hM : ∀ x, ‖A x‖ * ‖B x‖ ≤ M) :
    Integrable (fun x => inner ℝ (a x • A x) (B x)) μ := by
  refine Integrable.mono' ((ha.integrable one_le_two).norm.const_mul M)
    ((ha.aestronglyMeasurable.smul hA.aestronglyMeasurable).inner hB.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs (inner ℝ _ _), real_inner_smul_left, abs_mul]
  calc |a x| * |inner ℝ (A x) (B x)| ≤ |a x| * (‖A x‖ * ‖B x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ M * ‖a x‖ := by
        rw [Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

end PaperFormalization.Internal

end
