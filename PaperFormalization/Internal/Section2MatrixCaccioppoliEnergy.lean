module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2MatrixCaccioppoliTrace
import PaperFormalization.Internal.Section2MatrixCaccioppoliCutoff
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, matrix Hölder estimate: the Caccioppoli energy inequality for a general cutoff. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The boundary term of the Caccioppoli identity is at most `Kq·Ku·σΓ(univ)`. -/
theorem section2_matrix_caccioppoli_rhs {n : ℕ} (hn : 2 ≤ n) {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {S : Set (𝔼 n)} (hS : S ⊆ frontier (W : Set (𝔼 n))) (v : ↥(Sobolev.h1_subspace W))
    (q : 𝔼 n → ℝ) {Ku Kq : ℝ} (hKq : 0 ≤ Kq)
    (hqb : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S, |q x| ≤ Kq)
    (hvb : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), |(v.val.fst : 𝔼 n → ℝ) x| ≤ Ku) :
    (∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S) ≤
      Kq * Ku * ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S
        Set.univ).toReal := by
  have hT := section2_matrix_caccioppoli_trace_abs_le hn hWb hWL v Ku hvb
  have hTS := hT.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
  have hfin : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      S) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hWb hWL).ne
      (measure_mono hS))
  have hb : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S,
      ‖q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x‖ ≤ Kq * Ku := by
    filter_upwards [hqb, hTS] with x h1 h2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hKq
  have h := norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, measureReal_def] at h
  exact (le_abs_self _).trans h

/-- The pointwise absorption, integrated. -/
theorem section2_matrix_caccioppoli_lhs {n : ℕ} {W : 𝒪 n} (u v : ↥(Sobolev.h1_subspace W))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) {L : ℝ}
    (hgL : ∀ y, ‖gradient η y‖ ≤ L)
    (hv2 : (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (W : Set (𝔼 n))]
      (fun x => (η x * η x) • (u.val.snd : 𝔼 n → 𝔼 n) x +
        ((u.val.fst : 𝔼 n → ℝ) x * (2 * η x)) • gradient η x)) :
    1 / 2 * (∫ x, η x * η x * ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n))) -
      2 * (∫ x, (u.val.fst : 𝔼 n → ℝ) x ^ 2 * ‖gradient η x‖ ^ 2
        ∂volume.restrict (W : Set (𝔼 n))) ≤
      ∫ x, inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) ((v.val.snd : 𝔼 n → 𝔼 n) x)
        ∂volume.restrict (W : Set (𝔼 n)) := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hgc : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp (hη1.continuous_fderiv one_ne_zero)
  have hint1 := section2_matrix_caccioppoli_int1 (Lp.memLp u.val.snd)
    (hη.continuous.aestronglyMeasurable (μ := volume.restrict (W : Set (𝔼 n))))
    fun y => abs_le.mpr ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  have hint2 := section2_matrix_caccioppoli_int2 (Lp.memLp u.val.fst)
    (hgc.aestronglyMeasurable (μ := volume.restrict (W : Set (𝔼 n)))) hgL
  have hlowint : Integrable (fun x => 1 / 2 * (η x * η x * ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖ ^ 2) -
      2 * ((u.val.fst : 𝔼 n → ℝ) x ^ 2 * ‖gradient η x‖ ^ 2)) (volume.restrict (W : Set (𝔼 n))) :=
    (hint1.const_mul (1 / 2)).sub (hint2.const_mul 2)
  have hup : Integrable (fun x => inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) ((v.val.snd : 𝔼 n → 𝔼 n) x))
      (volume.restrict (W : Set (𝔼 n))) := L2.integrable_inner (𝕜 := ℝ) u.val.snd v.val.snd
  have hpt : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)),
      1 / 2 * (η x * η x * ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖ ^ 2) -
        2 * ((u.val.fst : 𝔼 n → ℝ) x ^ 2 * ‖gradient η x‖ ^ 2) ≤
      inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) ((v.val.snd : 𝔼 n → 𝔼 n) x) := by
    filter_upwards [hv2] with x hx
    have hx' : (v.val.snd : 𝔼 n → 𝔼 n) x = (η x * η x) • (u.val.snd : 𝔼 n → 𝔼 n) x +
        ((u.val.fst : 𝔼 n → ℝ) x * (2 * η x)) • gradient η x := hx
    have hexp : inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) ((v.val.snd : 𝔼 n → 𝔼 n) x) =
        η x * η x * ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖ ^ 2 + (u.val.fst : 𝔼 n → ℝ) x * (2 * η x) *
          inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x) := by
      rw [hx', inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hp := section2_matrix_caccioppoli_pointwise (η x) ((u.val.fst : 𝔼 n → ℝ) x)
      (inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x)) ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖
      ‖gradient η x‖ (hη01 x).1 (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
    rw [hexp]
    linarith [hp]
  have hlow := integral_mono_ae hlowint hup hpt
  rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul] at hlow
  exact hlow

/-- The Caccioppoli energy inequality for a general cutoff `η` (`0 ≤ η ≤ 1`, `η = 0` off `B(x₀,3r)`). -/
theorem section2_matrix_caccioppoli_energy {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (x₀ : 𝔼 n)
    {W : 𝒪 n} (hWb : Bornology.IsBounded (W : Set (𝔼 n)))
    (hWL : Geometry.has_lipschitz_boundary W) {Γ : Set (𝔼 n)}
    (hΓ : Γ ⊆ frontier (W : Set (𝔼 n))) (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ)
    {Ku Kq : ℝ} (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq)
    (hub : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)),
      x ∈ Metric.ball x₀ (4 * r) → |(u.val.fst : 𝔼 n → ℝ) x| ≤ Ku)
    (hqb : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (Γ ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (Γ ∩ Metric.ball x₀ (4 * r)))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη0 : ∀ y, y ∉ Metric.ball x₀ (3 * r) → η y = 0) {L : ℝ}
    (hgL : ∀ y, ‖gradient η y‖ ≤ L) :
    1 / 2 * (∫ x, η x * η x * ‖(u.val.snd : 𝔼 n → 𝔼 n) x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n))) -
      2 * (∫ x, (u.val.fst : 𝔼 n → ℝ) x ^ 2 * ‖gradient η x‖ ^ 2
        ∂volume.restrict (W : Set (𝔼 n))) ≤
      Kq * Ku * ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (Γ ∩ Metric.ball x₀ (4 * r)) Set.univ).toReal := by
  have hηc : HasCompactSupport η := HasCompactSupport.intro (isCompact_closedBall x₀ (3 * r))
    fun y hy => hη0 y fun h => hy (Metric.ball_subset_closedBall h)
  obtain ⟨v, hv1, hv2⟩ := section2_matrix_caccioppoli_test u hη hηc
  have hvan := section2_matrix_caccioppoli_vanish hη0 hv1
  have hvb := section2_matrix_caccioppoli_vbound hr hη01 hη0 hKu hub hv1
  have hI := hid v hvan
  have hR := section2_matrix_caccioppoli_rhs hn hWb hWL (Set.inter_subset_left.trans hΓ) v q hKq hqb hvb
  have hL := section2_matrix_caccioppoli_lhs u v hη hη01 hgL hv2
  exact hL.trans (hI.le.trans hR)

end PaperFormalization.Internal

end
