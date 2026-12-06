module

public import PaperFormalization.Internal.GT836OddHolder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Flat conormal estimate, helpers: the fold map and Hölder bounds of even/odd reflections -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Left multiplication is monotone in `ℝ≥0∞`. -/
theorem gt836_v10b_mul_le_mul_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by
  gcongr

/-- Coordinates of the fold map `x ↦ x` (if `0 ≤ x_j`) / `R x` (otherwise). -/
theorem gt836_v10b_fold_apply {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) i =
      if i = j then |x j| else x i := by
  by_cases hx : 0 ≤ x j
  · rw [if_pos hx]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, abs_of_nonneg hx]
    · rw [if_neg hij]
  · rw [if_neg hx]
    by_cases hij : i = j
    · subst hij; simp [abs_of_neg (not_le.1 hx)]
    · simp [hij]

/-- The fold map is `1`-Lipschitz. -/
theorem gt836_v10b_fold_dist_le {n : ℕ} (j : Fin n) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)))
      (if 0 ≤ y j then y else
        (WithLp.toLp 2 (fun i => if i = j then -y i else y i) : EuclideanSpace ℝ (Fin n))) ≤
      dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [gt836_v10b_fold_apply, gt836_v10b_fold_apply]
  by_cases hij : i = j
  · subst hij
    simp only [if_pos rfl, Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
  · simp only [if_neg hij, le_refl]

/-- Hölder norms do not increase under precomposition with a `1`-Lipschitz map. -/
theorem gt836_v10b_eHolderNorm_comp_le {X Z Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Z] [PseudoEMetricSpace Y] (β : ℝ≥0) (f : Z → Y) (g : X → Z)
    (hg : ∀ x y, edist (g x) (g y) ≤ edist x y) :
    eHolderNorm β (f ∘ g) ≤ eHolderNorm β f := by
  unfold eHolderNorm
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  intro x y
  calc edist (f (g x)) (f (g y)) ≤ C * edist (g x) (g y) ^ (β : ℝ) := hC (g x) (g y)
    _ ≤ C * edist x y ^ (β : ℝ) := by
      gcongr
      exact hg x y

/-- The fold map sends the closed ball into its closed upper half. -/
theorem gt836_v10b_fold_mem {n : ℕ} (j : Fin n) {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) ∈
      {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} := by
  refine ⟨?_, ?_⟩
  · have h := gt836_v10b_fold_dist_le j x 0
    have h0 : (if 0 ≤ (0 : EuclideanSpace ℝ (Fin n)) j then (0 : EuclideanSpace ℝ (Fin n)) else
        (WithLp.toLp 2 (fun i => if i = j then -(0 : EuclideanSpace ℝ (Fin n)) i else
          (0 : EuclideanSpace ℝ (Fin n)) i) : EuclideanSpace ℝ (Fin n))) = 0 := by simp
    rw [h0] at h
    rw [Metric.mem_closedBall] at hx ⊢
    exact h.trans hx
  · show 0 ≤ (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) j
    rw [gt836_v10b_fold_apply, if_pos rfl]
    exact abs_nonneg _

/-- The fold map does not increase the norm. -/
theorem gt836_v10b_fold_norm_le {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)))‖ ≤ ‖x‖ := by
  have h := gt836_v10b_fold_dist_le j x 0
  have h0 : (if 0 ≤ (0 : EuclideanSpace ℝ (Fin n)) j then (0 : EuclideanSpace ℝ (Fin n)) else
      (WithLp.toLp 2 (fun i => if i = j then -(0 : EuclideanSpace ℝ (Fin n)) i else
        (0 : EuclideanSpace ℝ (Fin n)) i) : EuclideanSpace ℝ (Fin n))) = 0 := by simp
  rw [h0, dist_zero_right, dist_zero_right] at h
  exact h

/-- On the open upper half the fold map is the identity. -/
theorem gt836_v10b_fold_of_pos {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < x j) :
    (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) = x :=
  if_pos hx.le

/-- Even reflection: `C^β` quantity on the ball bounded by the closed upper half. -/
theorem gt836_v10b_even_c0_le {n : ℕ} (j : Fin n) (β : ℝ≥0) {ρ : ℝ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal |f (if 0 ≤ x.1 j then x.1 else
        (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) +
      eHolderNorm β (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ => f (if 0 ≤ x.1 j then x.1 else
        (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
    (⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j}, ENNReal.ofReal |f x|) +
      eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} => f x) := by
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ →
      {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} :=
    fun x => ⟨_, gt836_v10b_fold_mem j x.2⟩
  gcongr
  · exact iSup_le fun x => le_iSup (fun y : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
      ENNReal.ofReal |f y|) (g x)
  · exact gt836_v10b_eHolderNorm_comp_le β
      (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} => f x) g
      (fun x y => by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal (gt836_v10b_fold_dist_le j x.1 y.1))

/-- Odd reflection of a function vanishing on the plane: `C^β` quantity on the closed ball at most
twice the closed-upper-half quantity (odd Hölder extension, for the seminorm). -/
theorem gt836_v10b_odd_c0_le {n : ℕ} (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) {ρ : ℝ}
    (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, x j = 0 → f x = 0) :
    (⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal
        |(if 0 ≤ x.1 j then f x.1 else
          -f (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) +
      eHolderNorm β (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ =>
        (if 0 ≤ x.1 j then f x.1 else
          -f (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
    2 * ((⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j},
        ENNReal.ofReal |f x|) +
      eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
        f x)) := by
  set M := ⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j},
    ENNReal.ofReal |f x| with hM
  set H := eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
    f x) with hH
  have hsup : (⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal
        |(if 0 ≤ x.1 j then f x.1 else
          -f (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) ≤
      M := by
    refine iSup_le fun x => ?_
    have hm := gt836_v10b_fold_mem j x.2
    by_cases hx : 0 ≤ x.1 j
    · rw [if_pos hx] at hm ⊢
      exact le_iSup (fun y : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
        ENNReal.ofReal |f y|) ⟨x.1, hm⟩
    · rw [if_neg hx] at hm ⊢
      rw [abs_neg]
      exact le_iSup (fun y : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
        ENNReal.ofReal |f y|) ⟨_, hm⟩
  have hhol : eHolderNorm β (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ =>
        (if 0 ≤ x.1 j then f x.1 else
          -f (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
      2 * H := by
    by_cases htop : H = ⊤
    · rw [htop, ENNReal.mul_top two_ne_zero]
      exact le_top
    · exact gt836_odd_holder_extension n j ρ hρ β hβ0 hβ1 f hf0 (lt_top_iff_ne_top.2 htop)
  calc _ ≤ M + 2 * H := add_le_add hsup hhol
    _ ≤ 2 * M + 2 * H := by
      gcongr
      exact le_mul_of_one_le_left zero_le (by norm_num)
    _ = 2 * (M + H) := by ring

/-- A function with finite `β`-Hölder seminorm on a set (`0 < β`) is continuous on it. -/
theorem gt836_v10b_continuousOn_of_eHolderNorm {n : ℕ} (β : ℝ≥0) (hβ : 0 < β)
    {S : Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : eHolderNorm β (fun x : S => f x) ≠ ⊤) : ContinuousOn f S := by
  rw [continuousOn_iff_continuous_restrict]
  exact ((eHolderNorm_ne_top.1 h).holderWith).continuous hβ

/-- The GT `C^β` quantity is monotone in the set. -/
theorem gt836_v10b_c0_mono {n : ℕ} (β : ℝ≥0) {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (⨆ x : S, ENNReal.ofReal |g x|) + eHolderNorm β (fun x : S => g x) ≤
      (⨆ x : T, ENNReal.ofReal |g x|) + eHolderNorm β (fun x : T => g x) := by
  gcongr
  · exact iSup_le fun x => le_iSup (fun y : T => ENNReal.ofReal |g y|) ⟨x.1, hST x.2⟩
  · exact gt836_v10b_eHolderNorm_comp_le β (fun x : T => g x)
      (fun x : S => (⟨x.1, hST x.2⟩ : T)) (fun _ _ => le_rfl)

end PaperFormalization.Internal

end
