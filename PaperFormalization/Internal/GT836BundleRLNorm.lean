module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.H1Cutoff
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # H1 norm estimate for cutoff products, cutoff existence -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal.GT836Bundle

theorem rl_snd_norm_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (a1 : Lp ℝ 2 μ) (a2 b : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ x, |χ x| ≤ 1) (B : ℝ) (hB : ∀ x, ‖gradient χ x‖ ≤ B)
    (h : (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x => χ x • a2 x + a1 x • gradient χ x) :
    ‖b‖ ≤ ‖a2‖ + B * ‖a1‖ := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hχtop : MemLp χ ⊤ μ :=
    memLp_top_of_bound hχ.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x => by simpa using h01 x)
  have hgtop : MemLp (gradient χ) ⊤ μ :=
    memLp_top_of_bound hgrad_cont.aestronglyMeasurable B (Eventually.of_forall hB)
  have m1 : MemLp (fun x => χ x • a2 x) 2 μ := hχtop.smul (Lp.memLp a2)
  have m2 : MemLp (fun x => a1 x • gradient χ x) 2 μ := (Lp.memLp a1).smul hgtop
  let c1 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := m1.toLp _
  let c2 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := m2.toLp _
  have hbc : b = c1 + c2 := by
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_add c1 c2, m1.coeFn_toLp, m2.coeFn_toLp] with x hx hadd h1 h2
    rw [hx, hadd]; simp only [Pi.add_apply]; rw [h1, h2]
  have n1 : ‖c1‖ ≤ 1 * ‖a2‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [m1.coeFn_toLp] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h01 x) (norm_nonneg _)
  have n2 : ‖c2‖ ≤ B * ‖a1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [m2.coeFn_toLp] with x hx
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  calc ‖b‖ = ‖c1 + c2‖ := by rw [hbc]
    _ ≤ ‖c1‖ + ‖c2‖ := norm_add_le _ _
    _ ≤ ‖a2‖ + B * ‖a1‖ := by linarith

theorem rl_exists_cutoff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (ρ ρ' : ℝ) (hρ : ρ' < ρ) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, x ∉ Metric.ball x₀ ρ → χ x = 0) ∧
      (∀ x ∈ Metric.closedBall x₀ ρ', ∀ᶠ y in nhds x, χ y = 1) := by
  by_cases hpos : 0 < ρ
  · let rI : ℝ := (max ρ' 0 + ρ) / 2
    have h0 : 0 < rI := by
      have := le_max_right ρ' 0; simp only [rI]; linarith
    have h1 : rI < ρ := by
      have : max ρ' 0 < ρ := max_lt hρ hpos
      simp only [rI]; linarith
    have h2 : ρ' < rI := by
      have := le_max_left ρ' 0; simp only [rI]; linarith
    let b : ContDiffBump x₀ := ⟨rI, ρ, h0, h1⟩
    refine ⟨fun x => b x, b.contDiff, b.hasCompactSupport, fun x => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
    · intro x hx
      have : x ∉ Function.support (fun x => b x) := by
        rw [b.support_eq]; exact hx
      simpa using this
    · intro x hx
      have hxb : x ∈ Metric.ball x₀ rI := by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; linarith
      filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  · refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun x => ⟨le_rfl, zero_le_one⟩,
      fun x _ => rfl, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall] at hx
    have := dist_nonneg (x := x) (y := x₀)
    exfalso; linarith

theorem rl_gradient_eventually_one {d : ℕ} {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∀ᶠ y in nhds x, χ y = 1) : gradient χ x = 0 := by
  have h' : χ =ᶠ[nhds x] fun _ => (1 : ℝ) := h
  simp [gradient, h'.fderiv_eq]

theorem rl_gradient_mul {d : ℕ} (ψ χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => ψ y * χ y) x = ψ x • gradient χ x + χ x • gradient ψ x := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have h2 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  simp only [gradient]
  rw [fderiv_fun_mul (h1.differentiable one_ne_zero x) (h2.differentiable one_ne_zero x)]
  simp [map_add, map_smul]

theorem rl_aux1 (d x y : ℝ) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : d ^ 2 = x ^ 2 + y ^ 2) :
    x ≤ d ∧ y ≤ d := by
  constructor
  · apply (sq_le_sq₀ hx hd).mp; nlinarith [sq_nonneg y]
  · apply (sq_le_sq₀ hy hd).mp; nlinarith [sq_nonneg x]

theorem rl_aux2 (d x y : ℝ) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : d ^ 2 = x ^ 2 + y ^ 2) :
    d ≤ x + y := by
  apply (sq_le_sq₀ hd (by positivity)).mp; nlinarith

theorem rl_vec {F : Type*} [AddCommGroup F] [Module ℝ F] (V G Gψ : F) (c s P : ℝ)
    (h : c • V + s • G = V) : V - (P • G + c • Gψ) = c • (V - Gψ) + (s - P) • G := by
  have : V - (P • G + c • Gψ) = (V - (c • V + s • G)) + (c • (V - Gψ) + (s - P) • G) := by module
  rw [this, h, sub_self, zero_add]

end PaperFormalization.Internal.GT836Bundle
