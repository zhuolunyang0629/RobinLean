module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Internal.Section3AffineGeometry
public import PaperFormalization.Internal.GapDomainBasic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Section 5 (Lemma 5.5): flattened straight paths in the gap

For two points of the gap whose horizontal parts lie on a segment inside the chart ball, the path
whose horizontal part is the straight segment and whose vertical part keeps a linearly interpolated
relative height in the gap `(h₁ - ε/2, h₀ + ε/2)` stays in the gap. Its speed is controlled by the
horizontal and vertical increments and by the ratio `Λ` of gap heights along the segment
(`section5_uh_gap_path_increment`). Elementary weight comparisons for `ε + ‖t‖²` are included. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The graphs of the source geometry are `c₂`-Lipschitz on the chart ball. -/
theorem section5_uh_graph_lipschitz {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (i : Fin 2)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R)
    (ht' : t' ∈ Metric.ball 0 R) :
    |h i t - h i t'| ≤ c₂ * ‖t - t'‖ := by
  have hdiff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      DifferentiableAt ℝ (h i) z := fun z hz =>
    ((hg.1 i).2.2.differentiableOn_one).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hb := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    hdiff (fun z hz => section3_graph_deriv_norm_le hg hc₂ i hz) ht' ht
  simpa only [Real.norm_eq_abs] using hb

/-- Every clipped gap patch is open. -/
theorem section5_uh_gap_set_isOpen {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R))
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    IsOpen (section3GapSet Set.univ a Q ε R h ξ s) := by
  have hfull := section3_gap_set_isOpen a Q ε R h hh
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hball : IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst - ξ‖ < s} :=
    isOpen_lt (hp.sub continuous_const).norm continuous_const
  convert hfull.inter hball using 1
  ext x
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩
    exact ⟨⟨trivial, h1, h2, h3, by simpa only [sub_zero] using h1⟩, h4⟩
  · rintro ⟨⟨-, h1, h2, h3, -⟩, h4⟩
    exact ⟨trivial, h1, h2, h3, h4⟩

/-- Moving the horizontal point by at most `D` with `4 D² < ε + ‖t‖²` divides the weight
`ε + ‖t‖²` by at most `4`. -/
theorem section5_uh_weight_lower {d : ℕ} {ε D : ℝ} {t t' : EuclideanSpace ℝ (Fin d)}
    (hε : 0 ≤ ε) (htt : ‖t' - t‖ ≤ D) (hclose : 4 * D ^ 2 < ε + ‖t‖ ^ 2) :
    (ε + ‖t‖ ^ 2) / 4 ≤ ε + ‖t'‖ ^ 2 := by
  have hD : 0 ≤ D := (norm_nonneg _).trans htt
  have htri : ‖t‖ - ‖t'‖ ≤ D := by
    have h1 := norm_sub_norm_le t t'
    rw [norm_sub_rev] at h1
    linarith
  have hT := norm_nonneg t
  have hT' := norm_nonneg t'
  rcases le_or_gt D ‖t‖ with hDT | hDT
  · have hsq : (‖t‖ - D) ^ 2 ≤ ‖t'‖ ^ 2 := by
      have h0 : 0 ≤ ‖t‖ - D := by linarith
      nlinarith
    rcases le_or_gt ‖t‖ (2 * D) with h2 | h2
    · nlinarith [mul_nonneg hD (show 0 ≤ 2 * D - ‖t‖ by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 3 * ‖t‖ - 2 * D by linarith)
        (show 0 ≤ ‖t‖ - 2 * D by linarith)]
  · have hTD : ‖t‖ ^ 2 ≤ D ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖t'‖]

/-- Moving the horizontal point by at most `D` changes `‖t‖²` by at most a factor 2 plus `2 D²`. -/
theorem section5_uh_weight_upper {d : ℕ} {D : ℝ} {t t' : EuclideanSpace ℝ (Fin d)}
    (htt : ‖t' - t‖ ≤ D) : ‖t'‖ ^ 2 ≤ 2 * ‖t‖ ^ 2 + 2 * D ^ 2 := by
  have h1 : ‖t'‖ ≤ ‖t‖ + D := by
    have := norm_sub_norm_le t' t
    linarith
  have h2 : ‖t'‖ * ‖t'‖ ≤ (‖t‖ + D) * (‖t‖ + D) :=
    mul_le_mul h1 h1 (norm_nonneg _) ((norm_nonneg _).trans h1)
  nlinarith [sq_nonneg (‖t‖ - D)]

/-- Points of a segment are no farther from its left end than the right end is. -/
theorem section5_uh_segment_norm_sub_le {d : ℕ} {t₀ t₁ t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ segment ℝ t₀ t₁) : ‖t - t₀‖ ≤ ‖t₁ - t₀‖ := by
  rw [segment_eq_image'] at ht
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := ht
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
  nlinarith [norm_nonneg (t₁ - t₀)]

/-- The chart norm of a pair is at most the sum of the norms. -/
theorem section5_uh_toLp_norm_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ‖WithLp.toLp 2 (z, s)‖ ≤ ‖z‖ + |s| := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  nlinarith [mul_nonneg (norm_nonneg z) (abs_nonneg s), sq_abs s]

/-- Derivative of the flattened straight path (horizontal part `t₀ + τ Δt`, relative height
`σ₀ + τ Δσ`). -/
theorem section5_uh_path_hasDerivAt {d : ℕ} (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ₀ Δσ τ : ℝ) (t₀ Δt : EuclideanSpace ℝ (Fin d))
    (h0d : DifferentiableAt ℝ (h 0) (t₀ + τ • Δt))
    (h1d : DifferentiableAt ℝ (h 1) (t₀ + τ • Δt)) :
    HasDerivAt (fun τ : ℝ => WithLp.toLp 2 (t₀ + τ • Δt, (h 1 (t₀ + τ • Δt) - ε / 2) +
        (σ₀ + τ * Δσ) * (ε + h 0 (t₀ + τ • Δt) - h 1 (t₀ + τ • Δt))))
      (WithLp.toLp 2 (Δt, fderiv ℝ (h 1) (t₀ + τ • Δt) Δt +
        (Δσ * (ε + h 0 (t₀ + τ • Δt) - h 1 (t₀ + τ • Δt)) +
          (σ₀ + τ * Δσ) * (fderiv ℝ (h 0) (t₀ + τ • Δt) Δt -
            fderiv ℝ (h 1) (t₀ + τ • Δt) Δt)))) τ := by
  have hT : HasDerivAt (fun τ : ℝ => t₀ + τ • Δt) Δt τ := by
    simpa using ((hasDerivAt_id' τ).smul_const Δt).const_add t₀
  have hh0 : HasDerivAt (fun τ : ℝ => h 0 (t₀ + τ • Δt))
      (fderiv ℝ (h 0) (t₀ + τ • Δt) Δt) τ := h0d.hasFDerivAt.comp_hasDerivAt τ hT
  have hh1 : HasDerivAt (fun τ : ℝ => h 1 (t₀ + τ • Δt))
      (fderiv ℝ (h 1) (t₀ + τ • Δt) Δt) τ := h1d.hasFDerivAt.comp_hasDerivAt τ hT
  have hσ : HasDerivAt (fun τ : ℝ => σ₀ + τ * Δσ) Δσ τ := by
    simpa using ((hasDerivAt_id' τ).mul_const Δσ).const_add σ₀
  have hS := (hh1.sub_const (ε / 2)).add (hσ.mul ((hh0.const_add ε).sub hh1))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.hasFDerivAt.comp_hasDerivAt
    τ (hT.prodMk hS)

end PaperFormalization.Internal
