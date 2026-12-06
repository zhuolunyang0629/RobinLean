module

public import PaperFormalization.Internal.GT836ConormalCoverAux
public import Mathlib.Analysis.Real.Sqrt

/-! # Local conormal estimate: the flux density of the transformed conormal problem (input-free)

`q̂ = (q ∘ Ψ) √(1 + ‖∇b‖²)` (the flux of the flat equation) is continuous and `C^β` on any set mapped by `Ψ` onto graph
points of a coordinate epigraph, with the bound `N(1+M) + (N M + (1+M) N L^β)` — the flux hypothesis of the flat conormal estimate. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- `y ↦ √(1 + y²)` is `1`-Lipschitz. -/
theorem gt836_v10_sqrt_one_add_sq_sub (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have hA : |a| ≤ Real.sqrt (1 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hB : |b| ≤ Real.sqrt (1 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hA1 : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hB1 : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsum : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by linarith
  have key : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
    rw [← abs_of_pos hsum, ← abs_mul, ← abs_mul]
    congr 1
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + b ^ 2 by positivity)
    have e : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
        (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) =
        Real.sqrt (1 + a ^ 2) ^ 2 - Real.sqrt (1 + b ^ 2) ^ 2 := by ring
    rw [e, h1, h2]
    ring
  have hle : |a - b| * |a + b| ≤
      |a - b| * (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) :=
    mul_le_mul_of_nonneg_left ((abs_add_le a b).trans (add_le_add hA hB)) (abs_nonneg _)
  exact le_of_mul_le_mul_right (key ▸ hle) hsum

/-- The flux density `q̂ = (q ∘ Ψ) √(1 + ‖∇b‖²)` on a set `S` mapped by `Ψ` onto graph points of a
coordinate epigraph in `B(0, R)`: continuity and the `C^β` bound used by the flat conormal estimate. -/
theorem gt836_v10_flux_bound {n : ℕ} (j : Fin n) (β : ℝ≥0) {R L M N : ℝ} (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {S W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (hiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      x ∈ W ↔ b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) < x j)
    (hΨR : ∀ y ∈ S, Ψ y ∈ Metric.ball 0 R)
    (hgraph : ∀ y ∈ S, Ψ y j = b (WithLp.toLp 2 (fun i => if i = j then 0 else Ψ y i)))
    (hΨL : ∀ y ∈ S, ∀ y' ∈ S, dist (Ψ y) (Ψ y') ≤ L * dist y y') (hΨc : ContinuousOn Ψ S)
    (hqc : ContinuousOn q (frontier W ∩ Metric.ball 0 R))
    (hqs : ∀ x ∈ frontier W ∩ Metric.ball 0 R, |q x| ≤ N)
    (hqh : ∀ x ∈ frontier W ∩ Metric.ball 0 R, ∀ x' ∈ frontier W ∩ Metric.ball 0 R,
      |q x - q x'| ≤ N * dist x x' ^ (β : ℝ))
    (hDb : ∀ y ∈ S, ‖fderiv ℝ b y‖ ≤ M)
    (hDbh : ∀ y ∈ S, ∀ y' ∈ S, ‖fderiv ℝ b y - fderiv ℝ b y'‖ ≤ M * dist y y' ^ (β : ℝ))
    (hDbc : ContinuousOn (fderiv ℝ b) S) :
    ContinuousOn (fun y => q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) S ∧
    (⨆ x : S, ENNReal.ofReal |q (Ψ x) * Real.sqrt (1 + ‖fderiv ℝ b x‖ ^ 2)|) +
      eHolderNorm β (fun x : S => q (Ψ x) * Real.sqrt (1 + ‖fderiv ℝ b x‖ ^ 2)) ≤
      ENNReal.ofReal (N * (1 + M) + (N * M + (1 + M) * (N * L ^ (β : ℝ)))) := by
  have hG : ∀ y ∈ S, Ψ y ∈ frontier W ∩ Metric.ball 0 R := fun y hy =>
    ⟨gt836_v10_graph_mem_frontier j hW b hiff (Ψ y) (hΨR y hy) (hgraph y hy), hΨR y hy⟩
  have hβ0 : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hfs : ∀ y ∈ S, |q (Ψ y)| ≤ N := fun y hy => hqs _ (hG y hy)
  have hfh : ∀ y ∈ S, ∀ y' ∈ S, |q (Ψ y) - q (Ψ y')| ≤ (N * L ^ (β : ℝ)) * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy'
    refine (hqh _ (hG y hy) _ (hG y' hy')).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hL dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hΨL y hy y' hy') hβ0) hN
  have hgs : ∀ y ∈ S, |Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)| ≤ 1 + M := by
    intro y hy
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2) ≤ Real.sqrt ((1 + ‖fderiv ℝ b y‖) ^ 2) :=
          Real.sqrt_le_sqrt (by have := norm_nonneg (fderiv ℝ b y); ring_nf; linarith)
      _ = 1 + ‖fderiv ℝ b y‖ := Real.sqrt_sq (by positivity)
      _ ≤ 1 + M := by linarith [hDb y hy]
  have hgh : ∀ y ∈ S, ∀ y' ∈ S, |Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2) -
      Real.sqrt (1 + ‖fderiv ℝ b y'‖ ^ 2)| ≤ M * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy'
    refine (gt836_v10_sqrt_one_add_sq_sub _ _).trans ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    exact hDbh y hy y' hy'
  have h0A : 0 ≤ N * (1 + M) := mul_nonneg hN (by linarith)
  have h0H : 0 ≤ N * M + (1 + M) * (N * L ^ (β : ℝ)) :=
    add_nonneg (mul_nonneg hN hM)
      (mul_nonneg (by linarith) (mul_nonneg hN (Real.rpow_nonneg hL _)))
  refine ⟨?_, gt836_v10_c0_le_of_pointwise
    (f := fun y => q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) (A := N * (1 + M))
    (H := N * M + (1 + M) * (N * L ^ (β : ℝ))) β h0A h0H ?_ ?_⟩
  · have h1 : ContinuousOn (fun y => q (Ψ y)) S := hqc.comp hΨc (fun y hy => hG y hy)
    have h2 : ContinuousOn (fun y => Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) S :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hDbc.norm.pow 2))
    exact h1.mul h2
  · intro y hy
    show |q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)| ≤ N * (1 + M)
    rw [abs_mul]
    exact mul_le_mul (hfs y hy) (hgs y hy) (abs_nonneg _) hN
  · exact gt836_v10_holder_mul (f := fun y => q (Ψ y))
      (g := fun y => Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) (A := N) (B := 1 + M)
      (Hf := N * L ^ (β : ℝ)) (Hg := M) (β := (β : ℝ)) hfs hgs hfh hgh

end PaperFormalization.Internal

end
