module

public import PaperFormalization.Internal.Section7LinearSphere
public import PaperFormalization.Internal.Section4FibreMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Section 7, Lemma 7.3: the volume side of Gauss–Green on a ball

In a frame `K` with `(K (y, t)) j = t`, `∫_{B_r(c)} ∂_j F = ∫_{|y|<r} F(c + K(y, g y)) - F(c + K(y, -g y)) dy`,
`g y = √(r² - ‖y‖²)` (translation, the frame change of variables `fibreCoordinateEquiv`, Fubini and the
fundamental theorem of calculus on each vertical chord). -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- The distinguished frame direction is the coordinate vector. -/
theorem section7_linear_frame_dir {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t) :
    K (WithLp.toLp 2 (0, 1)) = EuclideanSpace.single j (1 : ℝ) := by
  apply ext_inner_right ℝ
  intro x
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have h1 : inner ℝ (K (WithLp.toLp 2 (0, 1))) x = inner ℝ (WithLp.toLp 2
      ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) (K.symm x) := by
    conv_lhs => rw [← K.apply_symm_apply x]
    exact K.inner_map_map _ _
  have hs : (K.symm x).ofLp.2 = x j := section7_linear_frame_snd hK x
  rw [h1, WithLp.prod_inner_apply, inner_zero_left, zero_add]
  change inner ℝ (1 : ℝ) (K.symm x).ofLp.2 = x j
  rw [hs]
  simp

/-- Vertical chords: the fundamental theorem of calculus along `σ ↦ c + K(t, σ)`. -/
theorem section7_linear_chord_ftc {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (c : EuclideanSpace ℝ (Fin n)) {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 1 F)
    (t : EuclideanSpace ℝ (Fin (n - 1))) {a : ℝ} (ha : 0 ≤ a) :
    ∫ σ in Ioo (-a) a, fderiv ℝ F (c + K (WithLp.toLp 2 (t, σ))) (EuclideanSpace.single j (1 : ℝ)) =
      F (c + K (WithLp.toLp 2 (t, a))) - F (c + K (WithLp.toLp 2 (t, -a))) := by
  have hdir := section7_linear_frame_dir hK
  have hline : ∀ σ : ℝ, c + K (WithLp.toLp 2 (t, σ)) =
      (c + K (WithLp.toLp 2 (t, 0))) + σ • K (WithLp.toLp 2 (0, 1)) := fun σ => by
    rw [add_assoc, ← map_smul, ← map_add]
    congr 2
    refine (WithLp.ofLp_injective 2) ?_
    ext <;> simp
  have hfun : (fun σ : ℝ => c + K (WithLp.toLp 2 (t, σ))) =
      fun σ : ℝ => (c + K (WithLp.toLp 2 (t, 0))) + σ • K (WithLp.toLp 2 (0, 1)) := funext hline
  have hder : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => F (c + K (WithLp.toLp 2 (t, σ))))
      (fderiv ℝ F (c + K (WithLp.toLp 2 (t, σ))) (EuclideanSpace.single j (1 : ℝ))) σ := fun σ => by
    have hl : HasDerivAt (fun σ : ℝ => c + K (WithLp.toLp 2 (t, σ))) (K (WithLp.toLp 2 (0, 1))) σ := by
      rw [hfun]
      simpa using ((hasDerivAt_id σ).smul_const (K (WithLp.toLp 2 (0, 1)))).const_add
        (c + K (WithLp.toLp 2 (t, 0)))
    have hF' := (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt σ hl
    rw [hdir] at hF'
    exact hF'
  have hcont : Continuous fun σ : ℝ =>
      fderiv ℝ F (c + K (WithLp.toLp 2 (t, σ))) (EuclideanSpace.single j (1 : ℝ)) := by
    have hc1 : Continuous fun σ : ℝ => c + K (WithLp.toLp 2 (t, σ)) := by
      rw [hfun]
      fun_prop
    exact ((hF.continuous_fderiv one_ne_zero).comp hc1).clm_apply continuous_const
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hder σ)
    (hcont.intervalIntegrable _ _)

/-- Volume side of Gauss–Green on a ball, in a frame. -/
theorem section7_linear_ball_volume {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ 1 F) :
    ∫ x in ball c r, fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ)) =
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        (F (c + K (WithLp.toLp 2 (t, Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) -
          F (c + K (WithLp.toLp 2 (t, -Real.sqrt (r ^ 2 - ‖t‖ ^ 2))))) := by
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x => fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))
  have hG : Continuous G := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let f : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun p => G (c + K (WithLp.toLp 2 p))
  have hf : Continuous f := hG.comp (continuous_const.add (K.continuous.comp (by fun_prop)))
  let S : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2}
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  -- translation
  have h1 : ∫ x in ball c r, G x = ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) r, G (c + z) := by
    have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) c
      ).setIntegral_preimage_emb (measurableEmbedding_addLeft c) G (ball c r)
    have hpre : (fun x => c + x) ⁻¹' ball c r = ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      ext z
      simp [dist_eq_norm]
    rw [hpre] at h
    exact h.symm
  -- frame change of variables
  have h2 : ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) r, G (c + z) =
      ∫ p in S, f p ∂((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) := by
    have h := integral_fibreCoordinateEquiv K.symm (s := S) f
    have hpre : (fibreCoordinateEquiv K.symm) ⁻¹' S = ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      ext y
      simp only [mem_preimage, fibreCoordinateEquiv_apply, S, mem_setOf_eq, mem_ball_zero_iff]
      have hn := WithLp.prod_norm_sq_eq_of_L2 (K.symm y)
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] at hn
      rw [← hn]
      exact sq_lt_sq₀ (norm_nonneg _) hr.le
    rw [hpre] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
    simp only [f, fibreCoordinateEquiv_apply]
    have e : WithLp.toLp 2 ((K.symm y).fst, (K.symm y).snd) = K.symm y := rfl
    rw [e, K.apply_symm_apply]
  -- Fubini
  have hint : IntegrableOn f S
      ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) := by
    have hcpt : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r ×ˢ Icc (-r) r) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    refine (hf.continuousOn.integrableOn_compact hcpt).mono_set ?_
    rintro ⟨t, σ⟩ hp
    simp only [S, mem_setOf_eq] at hp
    have h0 := norm_nonneg t
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      nlinarith
    · nlinarith
    · nlinarith
  have h3 : ∫ p in S, f p ∂((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) =
      ∫ t, ∫ σ, S.indicator f (t, σ) := by
    rw [← integral_indicator hSo.measurableSet]
    exact integral_prod _ ((integrable_indicator_iff hSo.measurableSet).2 hint)
  -- chords
  have h4 : (fun t => ∫ σ, S.indicator f (t, σ)) = (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r).indicator
      (fun t => F (c + K (WithLp.toLp 2 (t, Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) -
        F (c + K (WithLp.toLp 2 (t, -Real.sqrt (r ^ 2 - ‖t‖ ^ 2))))) := by
    funext t
    have h0 := norm_nonneg t
    by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r
    · rw [indicator_of_mem ht]
      have ht' : ‖t‖ < r := by simpa using ht
      have hpos : 0 ≤ r ^ 2 - ‖t‖ ^ 2 := by nlinarith
      have hgsq := Real.sq_sqrt hpos
      have hg := Real.sqrt_nonneg (r ^ 2 - ‖t‖ ^ 2)
      have hind : (fun σ => S.indicator f (t, σ)) =
          (Ioo (-Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) (Real.sqrt (r ^ 2 - ‖t‖ ^ 2))).indicator
            (fun σ => f (t, σ)) := by
        funext σ
        have hmem : (t, σ) ∈ S ↔ σ ∈ Ioo (-Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) (Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) := by
          simp only [S, mem_setOf_eq, mem_Ioo]
          constructor
          · intro h
            have h' : σ ^ 2 < Real.sqrt (r ^ 2 - ‖t‖ ^ 2) ^ 2 := by rw [hgsq]; linarith
            exact abs_lt.mp (abs_lt_of_sq_lt_sq h' hg)
          · rintro ⟨h1, h2⟩
            have h' := sq_lt_sq' h1 h2
            rw [hgsq] at h'
            linarith
        by_cases hσ : σ ∈ Ioo (-Real.sqrt (r ^ 2 - ‖t‖ ^ 2)) (Real.sqrt (r ^ 2 - ‖t‖ ^ 2))
        · rw [indicator_of_mem hσ, indicator_of_mem (hmem.2 hσ)]
        · rw [indicator_of_notMem hσ, indicator_of_notMem (fun h => hσ (hmem.1 h))]
      rw [hind, integral_indicator measurableSet_Ioo]
      exact section7_linear_chord_ftc hK c hF t hg
    · rw [indicator_of_notMem ht]
      have ht' : r ≤ ‖t‖ := by simpa using ht
      have hz : (fun σ => S.indicator f (t, σ)) = fun _ => 0 := by
        funext σ
        refine indicator_of_notMem (fun h => ?_) _
        simp only [S, mem_setOf_eq] at h
        nlinarith
      rw [hz, integral_zero]
  rw [h1, h2, h3, h4, integral_indicator measurableSet_ball]

end PaperFormalization.Internal

end
