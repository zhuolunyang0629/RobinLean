module

public import PaperFormalization.Internal.Section2MatrixHolderLocal
import PaperFormalization.Internal.Section2MatrixCaccioppoliCutoff
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! # Matrix Hölder estimate (GT 8.36 route): cutoffs and the exponent iteration

`section2_matrix_holder_cutoff` gives cutoffs between two radii with a gradient bound chosen before the
centre; `section2_matrix_holder_iterate` iterates the exponent step along exponents `p j` and radii `ρ j`,
with the recursively defined constants `A j` (all chosen before the placement and the data). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Cutoff between the radii `a < b`, with gradient bound `L` chosen before the centre. -/
theorem section2_matrix_holder_cutoff (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x₀ : 𝔼 n), ∃ (η : 𝔼 n → ℝ), ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      tsupport η ⊆ Metric.ball x₀ b ∧ (∀ y ∈ Metric.ball x₀ a, η y = 1) ∧
      (∀ y ∈ Metric.ball x₀ a, gradient η y = 0) ∧
      (∀ y, y ∉ Metric.ball x₀ b → gradient η y = 0) ∧
      (∀ y, ‖gradient η y‖ ≤ L) ∧ Continuous (gradient η) := by
  let f : ContDiffBump (0 : 𝔼 n) := ⟨a, (a + b) / 2, ha, by linarith⟩
  have hf1 : ContDiff ℝ 1 (f : 𝔼 n → ℝ) := (f.contDiff (n := ⊤)).of_le (by simp)
  have hgc : Continuous (gradient (f : 𝔼 n → ℝ)) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp (hf1.continuous_fderiv one_ne_zero)
  have hgs : HasCompactSupport (gradient (f : 𝔼 n → ℝ)) :=
    (f.hasCompactSupport.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (𝔼 n)).symm)
  obtain ⟨L, hL⟩ := hgc.bounded_above_of_compact_support hgs
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun x₀ => ?_⟩
  have hgr : ∀ y, gradient (fun y => (f : 𝔼 n → ℝ) (y - x₀)) y = gradient (f : 𝔼 n → ℝ) (y - x₀) :=
    fun y => section2_matrix_caccioppoli_gradient_translate _ x₀ y
  have hts : tsupport (f : 𝔼 n → ℝ) ⊆ Metric.ball 0 b := by
    rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (a + b) / 2 < b by linarith)
  refine ⟨fun y => f (y - x₀), f.contDiff.comp (contDiff_id.sub contDiff_const),
    fun y => ⟨f.nonneg, f.le_one⟩, ?_, ?_, ?_, ?_, fun y => by rw [hgr]; exact hL _, ?_⟩
  · have hsub : tsupport (fun y => (f : 𝔼 n → ℝ) (y - x₀)) ⊆ Metric.closedBall x₀ ((a + b) / 2) := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      have hy' : y - x₀ ∈ Function.support (f : 𝔼 n → ℝ) := hy
      rw [f.support_eq] at hy'
      have hy'' : dist (y - x₀) 0 < (a + b) / 2 := hy'
      rw [dist_zero_right] at hy''
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hy''.le
    exact hsub.trans (Metric.closedBall_subset_ball (by linarith))
  · intro y hy
    have h : ‖y - x₀‖ ≤ a := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact hy.le
    exact f.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)
  · intro y hy
    rw [hgr]
    have hyb : y - x₀ ∈ Metric.ball (0 : 𝔼 n) a := by
      rw [Metric.mem_ball, dist_zero_right]
      rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hev : (f : 𝔼 n → ℝ) =ᶠ[𝓝 (y - x₀)] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with z hz
      exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    show (InnerProductSpace.toDual ℝ (𝔼 n)).symm (fderiv ℝ (f : 𝔼 n → ℝ) (y - x₀)) = 0
    rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
  · intro y hy
    rw [hgr]
    apply Section2Adequacy.gradient_zero_of_not_mem_tsupport
    intro hmem
    apply hy
    have h := hts hmem
    rw [Metric.mem_ball, dist_zero_right] at h
    rw [Metric.mem_ball, dist_eq_norm]
    exact h
  · rw [show gradient (fun y => (f : 𝔼 n → ℝ) (y - x₀)) = fun y => gradient (f : 𝔼 n → ℝ) (y - x₀)
      from funext hgr]
    exact hgc.comp (continuous_id.sub continuous_const)

/-- The exponent iteration on `W` near `x₀`. -/
theorem section2_matrix_holder_iterate {n : ℕ} (hn : 2 ≤ n) {W K : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {x₀ : 𝔼 n} {r : ℝ} (hr : 0 < r) {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hfr : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) {Ku Kq : ℝ} (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq)
    (hu : eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku)
    (hqm : AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r))))
    (hqK : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier D ∩ Metric.ball x₀ (4 * r)))
    (p ρ N L : ℕ → ℝ) (A : ℕ → ℝ≥0∞)
    (hN : ∀ j, section2_matrix_e1_grad_bound n (p (j + 1)) K (N j))
    (hs0 : ∀ j, 0 < p (j + 1) * n / (p (j + 1) + n))
    (hpp : ∀ j, p (j + 1) * n / (p (j + 1) + n) ≤ p j)
    (hρ : ∀ j, ρ (j + 1) ≤ ρ j) (hρ0 : ρ 0 ≤ 3 * r) (hL : ∀ j, 0 ≤ L j)
    (hcut : ∀ j, ∃ η : 𝔼 n → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      tsupport η ⊆ Metric.ball x₀ (ρ j) ∧ (∀ y ∈ Metric.ball x₀ (ρ (j + 1)), η y = 1) ∧
      (∀ y ∈ Metric.ball x₀ (ρ (j + 1)), gradient η y = 0) ∧
      (∀ y, y ∉ Metric.ball x₀ (ρ j) → gradient η y = 0) ∧
      (∀ y, ‖gradient η y‖ ≤ L j) ∧ Continuous (gradient η))
    (hA : ∀ j, A (j + 1) = ENNReal.ofReal (N j) *
      (volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^ (ENNReal.ofReal (p (j + 1))).toReal⁻¹ *
          ENNReal.ofReal (L j) +
        ENNReal.ofReal (L j) * (A j * volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^
          (1 / (ENNReal.ofReal (p (j + 1) * n / (p (j + 1) + n))).toReal -
            1 / (ENNReal.ofReal (p j)).toReal)) + 1))
    (h0 : MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (p 0))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ 0))) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (p 0))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ 0))) ≤
          A 0 * ENNReal.ofReal (Ku + Kq)) :
    ∀ j, MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (p j))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ j))) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (p j))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ j))) ≤
          A j * ENNReal.ofReal (Ku + Kq) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨η, hη, hη01, hηs, hη1, hdη1, hdη0, hdη, hdηc⟩ := hcut j
    have hρj : ρ j ≤ 3 * r := (antitone_nat_of_succ_le hρ (Nat.zero_le j)).trans hρ0
    obtain ⟨v, -, -, hGm, hGb, hvb⟩ := section2_matrix_holder_local_step hn hWb hWL hr hWD hDK hKD
      hfr u q hKu hKq hu hqm hqK hid (hN j) (hs0 j) (hpp j) hη hη01 hηs hρj (hρ j) hη1 hdη1 hdη0
      hdη hdηc ih.1
    refine ⟨hGm, hGb.trans (hvb.trans ?_)⟩
    rw [Measure.addHaar_ball_center, hA j]
    have h1 : ENNReal.ofReal (Ku * L j) ≤ ENNReal.ofReal (L j) * ENNReal.ofReal (Ku + Kq) := by
      rw [← ENNReal.ofReal_mul (hL j)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hL j])
    have h3 : ENNReal.ofReal Kq ≤ ENNReal.ofReal (Ku + Kq) := ENNReal.ofReal_le_ofReal (by linarith)
    calc _ ≤ ENNReal.ofReal (N j) *
          (volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^ (ENNReal.ofReal (p (j + 1))).toReal⁻¹ *
              (ENNReal.ofReal (L j) * ENNReal.ofReal (Ku + Kq)) +
            ENNReal.ofReal (L j) * ((A j * ENNReal.ofReal (Ku + Kq)) *
              volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^
              (1 / (ENNReal.ofReal (p (j + 1) * n / (p (j + 1) + n))).toReal -
                1 / (ENNReal.ofReal (p j)).toReal)) +
            ENNReal.ofReal (Ku + Kq)) :=
          mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right h1 _)
            (mul_le_mul_right (mul_le_mul_left ih.2 _) _)) h3) _
      _ = _ := by ring

end PaperFormalization.Internal

end
