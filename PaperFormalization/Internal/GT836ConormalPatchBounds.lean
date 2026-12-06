module

public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Local conormal estimate: pointwise bounds from the patch hypotheses (input-free)

Sup/Hölder bounds of `q` and `fderiv b`, and the Lipschitz bound of the chart `Ψ`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- Pointwise sup and Hölder bounds from a `section3SupNorm + section3HolderSeminorm` bound. -/
theorem gt836_v10_patch_q_bounds {n : ℕ} (β : ℝ≥0) {G : Set (EuclideanSpace ℝ (Fin n))}
    (q : EuclideanSpace ℝ (Fin n) → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (h : section3SupNorm G q + section3HolderSeminorm β G q ≤ ENNReal.ofReal N) :
    (∀ x ∈ G, |q x| ≤ N) ∧ ∀ x ∈ G, ∀ x' ∈ G, |q x - q x'| ≤ N * dist x x' ^ (β : ℝ) := by
  have h1 : section3SupNorm G q ≤ ENNReal.ofReal N := le_trans le_self_add h
  have h2 : section3HolderSeminorm β G q ≤ ENNReal.ofReal N := le_trans le_add_self h
  refine ⟨fun x hx => ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using (section3SupNorm_le_iff G q N hN).1 h1 x hx
  · intro x hx x' hx'
    have hH := (section3HolderSeminorm_le_iff_holderWith β G q N hN).1 h2
    have := hH.dist_le (⟨x, hx⟩ : G) ⟨x', hx'⟩
    simp only [Subtype.dist_eq, Real.dist_eq] at this
    exact this

/-- The `b`-hypothesis of the patch statement gives the sup and Hölder bounds of `fderiv b`. -/
theorem gt836_v10_patch_b_bounds {n : ℕ} (β : ℝ≥0) {R M : ℝ} (hM : 0 ≤ M)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbN : ((⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), ENNReal.ofReal |b x|) +
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), ENNReal.ofReal ‖fderiv ℝ b x‖) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R) => fderiv ℝ b x)
        ≤ ENNReal.ofReal M)) :
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R), ‖fderiv ℝ b y‖ ≤ M) ∧
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R),
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R),
      ‖fderiv ℝ b y - fderiv ℝ b y'‖ ≤ M * dist y y' ^ (β : ℝ) := by
  have h1 : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R)) (fderiv ℝ b) ≤
      ENNReal.ofReal M := le_trans (le_trans le_add_self le_self_add) hbN
  have h2 : section3HolderSeminorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R))
      (fderiv ℝ b) ≤ ENNReal.ofReal M := le_trans le_add_self hbN
  refine ⟨(section3SupNorm_le_iff _ _ M hM).1 h1, ?_⟩
  intro y hy y' hy'
  have hH := (section3HolderSeminorm_le_iff_holderWith β _ (fderiv ℝ b) M hM).1 h2
  have := hH.dist_le (⟨y, hy⟩ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R)) ⟨y', hy'⟩
  simp only [Subtype.dist_eq] at this
  rw [dist_eq_norm (fderiv ℝ b y)] at this
  exact this

/-- A `C¹` map on a ball with `‖DΨ‖ ≤ L` is `L`-Lipschitz there. -/
theorem gt836_v10_patch_psi_lip {n : ℕ} {s L : ℝ} {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiffOn ℝ 1 Ψ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s))
    (hΨL : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ Ψ y‖ ≤ L) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      dist (Ψ y) (Ψ y') ≤ L * dist y y' := by
  intro y hy y' hy'
  have hd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, DifferentiableAt ℝ Ψ x := fun x hx =>
    (hΨ.differentiableOn one_ne_zero x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) s).norm_image_sub_le_of_norm_fderiv_le hd hΨL hy' hy
  rw [dist_eq_norm, dist_eq_norm]
  simpa [norm_sub_rev] using this

end PaperFormalization.Internal

end
