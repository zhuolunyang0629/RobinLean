module

public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # V02 conormal chart: sidedness by a one-dimensional mean value argument -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_side {n : ℕ} (j : Fin n) {s : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dg : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, HasFDerivAt g (Dg z) z)
    (hlow : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      1 / 2 ≤ Dg z (PiLp.single 2 j (1 : ℝ)))
    (hzero : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, z j = 0 → g z = 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) :
    ∃ c : ℝ, 1 / 2 ≤ c ∧ g y = y j * c := by
  set p := gt836_normalProjection n j y
  have hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s := by
    rw [mem_ball_zero_iff] at hy ⊢
    exact (gt836_normalProjection_norm_le n j y).trans_lt hy
  have hpj : p j = 0 := by simp [p, gt836_normalProjection_apply]
  have hyp : y - p = y j • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [p, gt836_normalProjection_apply]
    · simp [p, gt836_normalProjection_apply, hij]
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      p + θ • (y - p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s := by
    intro θ hθ
    have h := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) s) hp hy (sub_nonneg.mpr hθ.2) hθ.1
      (by ring)
    convert h using 1
    simp only [smul_sub, sub_smul, one_smul]
    abel
  let φ : ℝ → ℝ := fun θ => g (p + θ • (y - p))
  let φ' : ℝ → ℝ := fun θ => Dg (p + θ • (y - p)) (y - p)
  have hφ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' θ) θ := by
    intro θ hθ
    have h1 : HasDerivAt (fun θ : ℝ => p + θ • (y - p)) (y - p) θ := by
      simpa using ((hasDerivAt_id' θ).smul_const (y - p)).const_add p
    exact (hg _ (hseg θ hθ)).comp_hasDerivAt θ h1
  obtain ⟨θ, hθ, hθeq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun θ hθ => (hφ θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => hφ θ (Set.Ioo_subset_Icc_self hθ))
  refine ⟨Dg (p + θ • (y - p)) (PiLp.single 2 j (1 : ℝ)),
    hlow _ (hseg θ (Set.Ioo_subset_Icc_self hθ)), ?_⟩
  have h0 : φ 0 = 0 := by simp [φ, hzero p hp hpj]
  have h1 : φ 1 = g y := by simp [φ]
  rw [h0, h1, sub_zero, sub_zero, div_one] at hθeq
  rw [← hθeq]
  simp only [φ', hyp, map_smul, smul_eq_mul]

end PaperFormalization.Internal

end
