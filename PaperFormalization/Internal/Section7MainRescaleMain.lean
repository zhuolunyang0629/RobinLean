module

public import PaperFormalization.Internal.Section7MainRescale

/-! # Theorem 1.2, rescaling: main theorem (Section7MainRescaleMain) -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem t7_rescale_forcing (n : ℕ) (R ε C β : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hε : 0 < ε)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (s : EuclideanSpace ℝ (Fin (n - 1))) (γ : ℝ)
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (t : EuclideanSpace ℝ (Fin (n - 1)))
    (h : ‖F (R • t)‖ ≤ C * ‖R • t‖ * (ε + ‖R • t‖ ^ 2) ∧
      |G (R • t) + γ⁻¹ * inner ℝ s (R • t)| ≤ C * (ε + ‖R • t‖ ^ 2) + C * ‖R • t‖ ^ (1 + β)) :
    ‖R⁻¹ • F (R • t)‖ ≤ C * (1 + R) ^ 3 * ‖t‖ * (ε / R ^ 2 + ‖t‖ ^ 2) ∧
    |G (R • t) + γ⁻¹ * inner ℝ (R • s) t| ≤
      C * (1 + R) ^ 3 * (ε / R ^ 2 + ‖t‖ ^ 2) + C * (1 + R) ^ 3 * ‖t‖ ^ (1 + β) := by
  have hn : ‖R • t‖ = R * ‖t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hi : inner ℝ (R • s) t = inner ℝ s (R • t) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hi]
  rw [hn] at h
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
    exact t7_rescale_F_bound hR hC (norm_nonneg t) hε.le h.1
  · exact t7_rescale_G_bound hR hC (norm_nonneg t) hε.le hβ0 hβ1 h.2

theorem section7_t7_rescale : t7_rescale_statement := by
  intro n hn R ε γ C β κ s b V hε hγ hεR hpkg
  obtain ⟨hR, hC, hβ, hβ1, hcont, hVb, ⟨vb, F, G, hae, hsol, hFG⟩, hsign⟩ := hpkg
  have hmaps := t7_rescale_ball_map (n - 1) R hR
  have hone : (0 : ℝ) < 1 := one_pos
  have hC' : 0 ≤ C * (1 + R) ^ 3 := by positivity
  refine ⟨hone, hC', hβ, hβ1, ?_, ?_, ?_, ?_⟩
  · exact hcont.comp (continuous_const_smul R).continuousOn hmaps
  · intro t ht
    exact (hVb _ (hmaps ht)).trans (le_mul_of_one_le_right hC (one_le_pow₀ (by linarith)))
  · refine ⟨section5DilationH1 (n - 1) R hR vb, fun t => R⁻¹ • F (R • t), fun t => G (R • t),
      ?_, ?_, ?_⟩
    · have h1 := section5_dilation_ae_eq (n - 1) R hR _ hae
      rw [section5_dilation_preimage_ball (n - 1) R hR] at h1
      exact (section5DilationH1_fst (n - 1) R hR vb).trans h1
    · exact section5_dilation_reduced_solution (n - 1) R ε γ hR hε hγ hεR vb _ F G
        (section5DilationH1_fst (n - 1) R hR vb) (section5DilationH1_snd (n - 1) R hR vb) hsol
    · filter_upwards [t7_rescale_ae_transfer (n - 1) R hR hFG] with t ht
      exact t7_rescale_forcing n R ε C β hR hC hε hβ.le hβ1 s γ F G t ht
  · intro t ht
    exact t7_rescale_sign n hn R κ hR b V t (hsign _ (hmaps ht))

end PaperFormalization.Internal

end
