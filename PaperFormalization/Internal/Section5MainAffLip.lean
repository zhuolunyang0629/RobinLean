module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperFormalization.Internal.Section5MainAffReal

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

variable {d : ℕ}

/-- The pairing with the gradient is the derivative applied to the vector. -/
theorem section5_aff_inner_gradient (h : EuclideanSpace ℝ (Fin d) → ℝ) (t b : EuclideanSpace ℝ (Fin d)) :
    inner ℝ b (gradient h t) = fderiv ℝ h t b := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Lipschitz estimate for the normalized datum, in terms of abstract bounds. -/
theorem section5_aff_gnew_lip (S : Set (EuclideanSpace ℝ (Fin d)))
    (g h ν : EuclideanSpace ℝ (Fin d) → ℝ) (Dh : EuclideanSpace ℝ (Fin d) → ℝ)
    (A bN c γ L M Ln Nb : ℝ) (b : EuclideanSpace ℝ (Fin d)) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hNb : 0 ≤ Nb)
    (hg : ∀ t ∈ S, ∀ t' ∈ S, |g t - g t'| ≤ L * ‖t - t'‖)
    (hh : ∀ t ∈ S, ∀ t' ∈ S, |h t - h t'| ≤ M * ‖t - t'‖)
    (hDh : ∀ t ∈ S, ∀ t' ∈ S, |Dh t - Dh t'| ≤ M * ‖t - t'‖)
    (hν : ∀ t ∈ S, ∀ t' ∈ S, |ν t - ν t'| ≤ Ln * ‖t - t'‖)
    (hν' : ∀ t ∈ S, |ν t| ≤ Nb) :
    ∀ t ∈ S, ∀ t' ∈ S,
      |(g t - A - inner ℝ b t - bN * (c + h t) - γ * (ν t / Real.sqrt (1 + Dh t ^ 2))) -
        (g t' - A - inner ℝ b t' - bN * (c + h t') - γ * (ν t' / Real.sqrt (1 + Dh t' ^ 2)))|
      ≤ (L + ‖b‖ + |bN| * M + γ * (Ln + Nb * M)) * ‖t - t'‖ := by
  intro t ht t' ht'
  have h1 := hg t ht t' ht'
  have h2 := hh t ht t' ht'
  have h3 : |inner ℝ b t - inner ℝ b t'| ≤ ‖b‖ * ‖t - t'‖ := by
    rw [← inner_sub_right]
    exact abs_real_inner_le_norm b (t - t')
  have h4 := section5_aff_div_sqrt_sub_le (ν t) (ν t') (Dh t) (Dh t') Ln Nb M ‖t - t'‖
    (norm_nonneg _) hNb (hν t ht t' ht') (hν' t' ht') (hDh t ht t' ht')
  have e : (g t - A - inner ℝ b t - bN * (c + h t) - γ * (ν t / Real.sqrt (1 + Dh t ^ 2))) -
        (g t' - A - inner ℝ b t' - bN * (c + h t') - γ * (ν t' / Real.sqrt (1 + Dh t' ^ 2))) =
      (g t - g t') - (inner ℝ b t - inner ℝ b t') - bN * (h t - h t') -
        γ * (ν t / Real.sqrt (1 + Dh t ^ 2) - ν t' / Real.sqrt (1 + Dh t' ^ 2)) := by ring
  rw [e]
  have h5 : |bN * (h t - h t')| ≤ |bN| * M * ‖t - t'‖ := by
    rw [abs_mul]; calc |bN| * |h t - h t'| ≤ |bN| * (M * ‖t - t'‖) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  have h6 : |γ * (ν t / Real.sqrt (1 + Dh t ^ 2) - ν t' / Real.sqrt (1 + Dh t' ^ 2))| ≤
      γ * ((Ln + Nb * M) * ‖t - t'‖) := by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left h4 hγ
  have tri : ∀ x y z w : ℝ, |x - y - z - w| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    calc |x - y - z - w| ≤ |x - y - z| + |w| := abs_sub _ _
      _ ≤ |x - y| + |z| + |w| := by gcongr; exact abs_sub _ _
      _ ≤ |x| + |y| + |z| + |w| := by gcongr; exact abs_sub _ _
  calc _ ≤ |g t - g t'| + |inner ℝ b t - inner ℝ b t'| + |bN * (h t - h t')| +
        |γ * (ν t / Real.sqrt (1 + Dh t ^ 2) - ν t' / Real.sqrt (1 + Dh t' ^ 2))| := tri _ _ _ _
    _ ≤ L * ‖t - t'‖ + ‖b‖ * ‖t - t'‖ + |bN| * M * ‖t - t'‖ + γ * ((Ln + Nb * M) * ‖t - t'‖) := by
        gcongr
    _ = _ := by ring

end PaperFormalization.Internal

end
