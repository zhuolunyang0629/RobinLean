module

public import PaperFormalization.Internal.Section8StepWGBounds
public import PaperFormalization.Internal.Section8StepWGStatements
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # STEPW-G (Section 8): the fibre path bound (sub-contract S2)

Along `τ ↦ X(τ t, z) = a + Q⁻¹(τ t, −ε/2 + h₁(τt) + (ε + h₀(τt) − h₁(τt))(z+ε)/(2ε))` the velocity
is `Q⁻¹(t, (λ∇h₀ + (1−λ)∇h₁)(τt) · t)`, of norm `≤ (1 + Λ)‖t‖` (`λ = (z+ε)/(2ε) ∈ (0,1)`), and
`|∇V| ≤ K (ε + τ²|t|²)^{-s} ≤ K τ^{-2s} |t|^{-2s}`; the fundamental theorem of calculus and
`∫₀¹ τ^{-2s} = 1/(1−2s)` give the bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace PaperFormalization.Internal

open PaperFormalization

/-- The velocity of the tangential fibre path. -/
theorem section8_stepwg_path_deriv {n : ℕ} {R₀ Λ ε z : ℝ} (hε : 0 < ε) (hz : z ∈ Set.Ioo (-ε) ε)
    (hΛ : 0 ≤ Λ) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hdh : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ‖fderiv ℝ (h i).val t‖ ≤ Λ)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) {τ : ℝ}
    (hτ : τ • t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ (1 + Λ) * ‖t‖ ∧
      HasDerivAt (fun τ : ℝ => a + Q.symm (WithLp.toLp 2 (τ • t, -ε / 2 + (h 1).val (τ • t) +
        (ε + (h 0).val (τ • t) - (h 1).val (τ • t)) * (z + ε) / (2 * ε)))) v τ := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (z + ε) / (2 * ε) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (by linarith [hz.1]) (by linarith)
  have hl1 : l ≤ 1 := hl ▸ (div_le_one (by linarith)).2 (by linarith [hz.2])
  have hd : ∀ i, HasFDerivAt (h i).val (fderiv ℝ (h i).val (τ • t)) (τ • t) := fun i =>
    (((h i).property.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hτ)).hasFDerivAt
  have e : (fun t' => -ε / 2 + (h 1).val t' + (ε + (h 0).val t' - (h 1).val t') * (z + ε) / (2 * ε)) =
      fun t' => (-ε / 2 + ε * l) + (l * (h 0).val t' + (1 - l) * (h 1).val t') := by
    funext t'; rw [hl]; ring
  have hy : HasFDerivAt
      (fun t' => -ε / 2 + (h 1).val t' + (ε + (h 0).val t' - (h 1).val t') * (z + ε) / (2 * ε))
      (l • fderiv ℝ (h 0).val (τ • t) + (1 - l) • fderiv ℝ (h 1).val (τ • t)) (τ • t) := by
    rw [e]
    exact (((hd 0).const_mul l).add ((hd 1).const_mul (1 - l))).const_add _
  have hpath : HasDerivAt (fun τ : ℝ => τ • t) t τ := by
    simpa using (hasDerivAt_id τ).smul_const t
  have hpair := hpath.prodMk (hy.comp_hasDerivAt τ hpath)
  have hL := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.hasFDerivAt.comp_hasDerivAt
    τ hpair
  have hQ := (Q.symm.hasFDerivAt.comp_hasDerivAt τ hL).const_add a
  refine ⟨_, ?_, hQ⟩
  have hD : ‖l • fderiv ℝ (h 0).val (τ • t) + (1 - l) • fderiv ℝ (h 1).val (τ • t)‖ ≤ Λ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - l)]
    have h0 := hdh 0 _ hτ
    have h1 := hdh 1 _ hτ
    nlinarith
  have hb : ‖(l • fderiv ℝ (h 0).val (τ • t) + (1 - l) • fderiv ℝ (h 1).val (τ • t)) t‖ ≤ Λ * ‖t‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  change ‖Q.symm (WithLp.toLp 2
    (t, (l • fderiv ℝ (h 0).val (τ • t) + (1 - l) • fderiv ℝ (h 1).val (τ • t)) t))‖ ≤ (1 + Λ) * ‖t‖
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  have hsq : ‖t‖ ^ 2 + ‖(l • fderiv ℝ (h 0).val (τ • t) + (1 - l) • fderiv ℝ (h 1).val (τ • t)) t‖ ^ 2
      ≤ ((1 + Λ) * ‖t‖) ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hb, mul_nonneg hΛ (sq_nonneg ‖t‖),
      norm_nonneg t]
  calc _ ≤ √(((1 + Λ) * ‖t‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 + Λ) * ‖t‖ := Real.sqrt_sq (by positivity)

/-- S2: the fibre path bound. -/
theorem section8_stepwg_fibre_path : section8_stepwg_fibre_path_statement := by
  intro n R₀ Λ s ε K hR₀ hΛ hs0 hs hε hK h hdh hδ a Q V hVd hgrad t ht z hz
  have h1s : 0 < 1 - 2 * s := by linarith
  have hCn : 0 ≤ (1 + Λ) / (1 - 2 * s) * K := mul_nonneg (div_nonneg (by linarith) h1s.le) hK
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [sub_self, abs_zero]
    exact mul_nonneg hCn (Real.rpow_nonneg (norm_nonneg _) _)
  have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
  -- the path and its derivative
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun τ : ℝ => V (a + Q.symm (WithLp.toLp 2 (τ • t,
      -ε / 2 + (h 1).val (τ • t) + (ε + (h 0).val (τ • t) - (h 1).val (τ • t)) * (z + ε) /
        (2 * ε)))) := ⟨_, rfl⟩
  have hnorm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖τ • t‖ = τ * ‖t‖ := fun τ hτ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have hsmall : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖τ • t‖ < R₀ / 2 := fun τ hτ => by
    rw [hnorm τ hτ]
    nlinarith [hτ.2, hτ.1]
  have hdiffC : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ c : ℝ, HasDerivAt φ c τ ∧
      |c| ≤ (1 + Λ) * ‖t‖ * (K * (ε + ‖τ • t‖ ^ 2) ^ (-s)) := by
    intro τ hτ
    have hτB : τ • t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
      mem_ball_zero_iff.2 (by linarith [hsmall τ hτ])
    obtain ⟨v, hv, hP⟩ := section8_stepwg_path_deriv hε hz hΛ h hdh a Q t hτB
    have hmem := section8_stepwg_fibre_mem (R₀ := R₀) hε (fun i => (h i).val) a Q (hδ _ hτB)
      (hsmall τ hτ) (by linarith) hz
    refine ⟨_, by rw [hφ]; exact (hVd _ hmem).hasFDerivAt.comp_hasDerivAt τ hP, ?_⟩
    have hg := hgrad _ hmem
    have hQ : (Q (a + Q.symm (WithLp.toLp 2 (τ • t, -ε / 2 + (h 1).val (τ • t) +
        (ε + (h 0).val (τ • t) - (h 1).val (τ • t)) * (z + ε) / (2 * ε))) - a)).fst = τ • t := by
      rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]
    rw [hQ] at hg
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact (mul_comm _ _).le.trans
      (mul_le_mul hv hg (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _)))
  have hderφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (deriv φ τ) τ := fun τ hτ => by
    obtain ⟨c, hc, -⟩ := hdiffC τ hτ
    exact hc.differentiableAt.hasDerivAt
  -- the pointwise bound on `(0, 1]`
  have hbd : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      ‖deriv φ τ‖ ≤ (1 + Λ) * K * ‖t‖ ^ (1 - 2 * s) * τ ^ (-2 * s) := by
    intro τ hτ
    have hτI : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    obtain ⟨c, hc, hcb⟩ := hdiffC τ hτI
    rw [hc.deriv, Real.norm_eq_abs]
    have hτt : 0 < ‖τ • t‖ := by rw [hnorm τ hτI]; exact mul_pos hτ.1 htpos
    have h1 : (ε + ‖τ • t‖ ^ 2) ^ (-s) ≤ (‖τ • t‖ ^ 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (‖τ • t‖ ^ 2) ^ (-s) = τ ^ (-2 * s) * ‖t‖ ^ (-2 * s) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _), hnorm τ hτI,
        Real.mul_rpow hτ.1.le (norm_nonneg _)]
      congr 2 <;> push_cast <;> ring
    have h3 : ‖t‖ * ‖t‖ ^ (-2 * s) = ‖t‖ ^ (1 - 2 * s) := by
      rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith : (0 : ℝ) < 1 + -2 * s).ne']
      congr 1; ring
    have hK' : 0 ≤ (1 + Λ) * ‖t‖ * K := mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hK
    calc |c| ≤ (1 + Λ) * ‖t‖ * (K * (ε + ‖τ • t‖ ^ 2) ^ (-s)) := hcb
      _ = (1 + Λ) * ‖t‖ * K * (ε + ‖τ • t‖ ^ 2) ^ (-s) := by ring
      _ ≤ (1 + Λ) * ‖t‖ * K * (τ ^ (-2 * s) * ‖t‖ ^ (-2 * s)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hK'
      _ = (1 + Λ) * K * (‖t‖ * ‖t‖ ^ (-2 * s)) * τ ^ (-2 * s) := by ring
      _ = (1 + Λ) * K * ‖t‖ ^ (1 - 2 * s) * τ ^ (-2 * s) := by rw [h3]
  -- integrability and the fundamental theorem of calculus
  have hgI : IntervalIntegrable (fun τ : ℝ => (1 + Λ) * K * ‖t‖ ^ (1 - 2 * s) * τ ^ (-2 * s))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hle : ∀ᵐ τ ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)),
      ‖deriv φ τ‖ ≤ (1 + Λ) * K * ‖t‖ ^ (1 - 2 * s) * τ ^ (-2 * s) := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ => hbd τ ?_
    rwa [Set.uIoc_of_le zero_le_one] at hτ
  have hint : IntervalIntegrable (deriv φ) volume 0 1 :=
    hgI.mono_fun' (measurable_deriv φ).aestronglyMeasurable hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ) (a := 0) (b := 1)
    (fun τ hτ => hderφ τ (by rwa [Set.uIcc_of_le zero_le_one] at hτ)) hint
  have hI := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun τ hτ => hbd τ hτ) hgI
  rw [hftc, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hI
  have h1 : φ 1 = V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) := by
    simp only [hφ, one_smul]
  have h0 : φ 0 = V (a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
      -ε / 2 + (h 1).val 0 + (ε + (h 0).val 0 - (h 1).val 0) * (z + ε) / (2 * ε)))) := by
    simp only [hφ, zero_smul]
  rw [← h1, ← h0, ← Real.norm_eq_abs]
  refine hI.trans (le_of_eq ?_)
  rw [Real.one_rpow, Real.zero_rpow (by linarith : (0 : ℝ) < -2 * s + 1).ne',
    show -2 * s + 1 = 1 - 2 * s by ring]
  ring

end PaperFormalization.Internal

end
