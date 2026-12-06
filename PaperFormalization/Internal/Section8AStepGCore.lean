module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8AStepGShift
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5UHPatchDecay
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5MainStepGenArith
public import PaperFormalization.Internal.GapDomainBasic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # ASTEP-G (Section 8): the abstract general step

Copy of `section5_main_step_general_of_core` with the Robin/S3C hypotheses replaced by `s8CentreGradient`
(second estimate) and STEP-W's output replaced by `s8WeightedInput` (shift `ℓ`, `|ℓ t| ≤ L₀‖t‖`). P5.1 at radius
`R₀/2` gives a continuous `v = b − ℓ` a.e.; the vertical deviation compares `V` with its
own fibre average `b` (no `ℓ`), the shift enters the sphere decay of `b − b(0)` (`Section8AStepGShift`, extra
`4L₀ max(1, R₀²) (ε + ρ²)^{m/2}`) and the outer sphere term (`|v| ≤ K + L₀R₀/2`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section5
open PaperFormalization.Internal.A52

/-- ASTEP-G: the abstract general step. -/
theorem section8_step_general : s8_step_general_statement := by
  intro hT51 n hn μ R₀ c₁ M hμ hR₀ hc₁ hM γbar K C₁ C₂ X L₀ hγ hK hX hL₀ σ' s δ hσ'0 hσ'1 hs0 hs
    hδ α₀ p hδp
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  have hR2 : (0 : ℝ) < R₀ / 2 := by positivity
  have hα0 : 0 < α₀ := section5_stepgen_alpha0_pos (by exact_mod_cast hn) (mul_pos hμ hγ)
  have hp0 : 0 < p := by show 0 < 1 + σ' - 2 * s; linarith
  have hmx : ∃ m : ℝ, m = min (min α₀ 1) p := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := hmx
  have hm0 : 0 < m := by rw [hm]; exact lt_min (lt_min hα0 one_pos) hp0
  have hm1 : m ≤ 1 := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hmNx : ∃ mN : ℝ≥0, (mN : ℝ) = m := ⟨⟨m, hm0.le⟩, rfl⟩
  obtain ⟨mN, hmN⟩ := hmNx
  have hmN1 : mN ≤ 1 := by rw [← NNReal.coe_le_coe, hmN, NNReal.coe_one]; exact hm1
  have hpa : p ≠ min α₀ 1 := by
    intro hpa; rw [hpa, sub_self, abs_zero] at hδp; linarith
  -- the constants: Prop 5.1 at radius `R₀/2`, A5
  have hTx := hT51 n hn hd (R₀ / 2) hR2 σ' s 1 δ hσ'0 hs0 hs one_pos hδ
  obtain ⟨CT, hCT, hT⟩ := hTx
  have hA5x := section5_patch_l2_from_sphere_decay n hd R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂
  obtain ⟨C5, hC5, hA5⟩ := hA5x
  have hKx : ∃ K' : ℝ, K' = K + L₀ * (R₀ / 2) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ := hKx
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have hA1x : ∃ A₁ : ℝ, A₁ = CT * (2 * 1 * X + 2 * K') * max 1 μ⁻¹ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ := hA1x
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hAx : ∃ A : ℝ, A = A₁ + 4 * L₀ * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAx
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hLgx : ∃ Lg : ℝ, Lg = K * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ := hLgx
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  have hLx : ∃ L : ℝ, L = Lg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R₀ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hLx
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCnx : ∃ Cn : ℝ, Cn = 4 * max C₂ 0 * (C5 * (A + L) + K * max 1 R₀) := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ := hCnx
  refine ⟨max 1 (max Cn (Lg * max 1 (R₀ / 16)⁻¹)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε hε hεR4 hεR16 h hgeom a Q V hV hVbd hCG ℓ hℓ hWI hvn hgrad
  rw [← hm]
  have hGo : IsOpen (section3GapSet Set.univ a Q ε R₀ h 0 R₀) :=
    section3_gap_set_isOpen a Q ε R₀ h (fun i => (hgeom.1 i).2.2.continuousOn)
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R₀ h 0 R₀) := hV.continuousOn
  -- the hypothesis in the `q^{-1/2}` form
  have hgrad' : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hξ : ‖(Q (x - a)).fst‖ < R₀ / 2 := by
      have := hx.2.2.2.2; rwa [sub_zero] at this
    have hD : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
    have hDX : ε + ‖(Q (x - a)).fst‖ ^ 2 ≤ R₀ ^ 2 := by
      linarith only [hεR16, sq_nonneg R₀,
        mul_self_lt_mul_self (norm_nonneg (Q (x - a)).fst) hξ]
    rw [hLg]
    exact (hgrad x hx).trans (section5_stepsym_grad_half hK hD hDX hs0 hs)
  -- the weighted input: the μ-divided reduced problem on `ball 0 (R₀/2)` for `b − ℓ`
  obtain ⟨hγ', vb, F, G, hvbf, hred, -, -, hwF, hwG⟩ := hWI
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hwF' : section5WeightedNorm (ε / μ) hεμ σ' s (Metric.ball 0 (R₀ / 2)) F ≤
      ENNReal.ofReal (1 * X) := by rw [one_mul]; exact hwF
  have hwG' : section5WeightedNorm (ε / μ) hεμ (σ' - 1) s (Metric.ball 0 (R₀ / 2)) G ≤
      ENNReal.ofReal (1 * X) := by rw [one_mul]; exact hwG
  -- Proposition 5.1 for the reduced problem
  have hμγ : 0 < μ * γbar := mul_pos hμ hγ'
  have hTy := hT (ε / μ) (μ * γbar) hεμ hμγ F G vb hred
    (lt_of_le_of_lt hwF' ENNReal.ofReal_lt_top) (lt_of_le_of_lt hwG' ENNReal.ofReal_lt_top)
  obtain ⟨v, hvc, hvw, hvmem, hvlim, hvdec⟩ := hTy
  -- the vertical average `b`: continuity, bound, and `v = b − ℓ` a.e.
  have hbx : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ := hbx
  have hbc : ContinuousOn b (Metric.ball 0 R₀) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbd
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbd t ht
  have hbc2 : ContinuousOn b (Metric.ball 0 (R₀ / 2)) := hbc.mono (ball_subset_ball (by linarith))
  have hae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))]
      fun t => b t - ℓ t := by
    rw [hbdef]; exact hvw.trans hvbf
  have hvK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2), |v t| ≤ K' := by
    rw [hK']
    exact section8_astepg_v_le hL₀ hR2.le b v ℓ hbc2 hvc hℓ hae
      (fun t ht => hbK t (ball_subset_ball (by linarith) ht))
  -- the outer pointed sphere term `A₀ ≤ 2K'` (the Tendsto clause)
  have hA₀ := section5_tg_outer_le hd hR2 (c := v 0) (hvK 0 (mem_ball_self hR2)) v hvc hvK hvmem
    hvlim
  -- sphere decay of `b` around `b(0)`: Prop 5.1 clause (iii) for `v`, plus the shift
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 4 →
      eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (A * (ε + ρ ^ 2) ^ ((mN : ℝ) / 2)) := by
    intro ρ hρ hρR
    have hx := hvdec ρ hρ (by linarith)
    obtain ⟨-, -, h3⟩ := hx
    have hv3 : eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (A₁ * (ε + ρ ^ 2) ^ ((mN : ℝ) / 2)) := by
      rw [hA₁, hmN]
      refine le_trans ?_ (section5_tg_decay_arith hCT.le zero_le_one hX hK'0 hε hμ hm0.le hm1
        hwF' hwG' hA₀)
      rw [hm]
      exact h3 hpa hδp
    have hsh := section8_astepg_sphere_shift hd hρ (by linarith : 2 * ρ ≤ R₀ / 2) hL₀ b v ℓ hbc2
      hvc hℓ hae
    have hq : ε + ρ ^ 2 ≤ R₀ ^ 2 := by
      linarith only [hεR16, sq_nonneg R₀, mul_self_lt_mul_self hρ.le hρR]
    refine hsh.trans ((add_le_add hv3 le_rfl).trans ?_)
    rw [hA]
    exact section8_astepg_decay_arith hA₁0 hL₀ hε hρ hq (NNReal.coe_nonneg mN) (by rw [hmN]; exact hm1)
  -- vertical deviation from `b`
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 4), ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t +
        (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) - b t| ≤
        L * (ε + ‖t‖ ^ 2) ^ ((mN : ℝ) / 2) := by
    rw [hbdef, hL, hmN]
    exact section5_ts_vertical_dev hR₀ hc₁ hc₂ hε hεR16 hLg0 hm0.le hm1 a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x hx).differentiableAt (hGo.mem_nhds hx))
      hVcW hVbd hgrad'
  -- A5 (centre value `b(0)`) and the second centre estimate at the small centres
  have hA5y := hA5 mN hmN1 ε A L (b 0) a Q h V b hε hεR16 hA0 hL0 hgeom hVcW
    (hbc.mono (ball_subset_ball (by linarith))) hvert hdecay
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 16),
      ‖fderiv ℝ V x₀‖ ≤ Cn * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by
    intro x₀ hx₀
    have hav := hA5y x₀ hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hS1 := hCG x₀ hx₀ (b 0)
      (C5 * (A + L) * section3Scale ε (Q (x₀ - a)).fst ^ (mN : ℝ)) (by positivity) hav
    have hN2 := section5_tg_patch_sub hR₀ hε hεR16 hx₀
    have hG := hS1.2 (fun x hx => hvn x (hN2 hx))
    rw [hmN] at hG
    have hG' : ‖fderiv ℝ V x₀‖ ≤ max C₂ 0 * (C5 * (A + L) *
        section3Scale ε (Q (x₀ - a)).fst ^ m / section3Scale ε (Q (x₀ - a)).fst + K) :=
      hG.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hξ : ‖(Q (x₀ - a)).fst‖ < R₀ / 16 := by
      have := hx₀.2.2.2.2; rwa [sub_zero] at this
    have hleg := section5_legal_small_gap_scale (n - 1) R₀ ε (Q (x₀ - a)).fst hR₀ hε hεR16
      (by linarith)
    have hrR : section3Scale ε (Q (x₀ - a)).fst ≤ R₀ := by
      linarith [norm_nonneg (Q (x₀ - a)).fst]
    rw [hCn]
    exact section5_stepsym_near_arith hε (Q (x₀ - a)).fst (le_max_right _ _) (by positivity) hK hrR
      hm0.le hm1 hG'
  exact section5_stepsym_assemble hR₀ hε hm0.le hm1 a Q _ V hgrad' hsmall hLg0 (le_max_right _ _)

end PaperFormalization.Internal

end
