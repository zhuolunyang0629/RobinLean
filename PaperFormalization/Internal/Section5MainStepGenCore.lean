module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5UHPatchDecay
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section5WeightedAdd
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5MainStepGenArith
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Theorem 1.5, general improvement step: one step, from the weighted reduction step and the centre gradient estimate

Given the weighted reduction step (`main_reduced_weighted_statement`) and the centre gradient estimate
(`s3_centre_gradient_statement`): the weighted reduction step ⇒ the μ-divided reduced problem on
`ball 0 (R₀/2)` with finite weights (the `G̃₂` weight by `section5_power_forcing_weight`);
Prop 5.1 clause (iii) at radius `R₀/2` ⇒ decay `(ε/μ + ρ²)^{m/2}`, `m = min(min(α₀,1), p)`, of the
vertical average `b` around `c₀ = b(0)` on the spheres, with outer term `A₀ ≤ 2K`
(`section5_tg_outer_le`); the patch estimate ⇒ patch `L²` amplitude `≲ r^m` at the small centres; the second centre
gradient estimate (`|∂ₙV| ≤ K` on the doubled patch `⊆ Ω_{3R₀/8}`) ⇒ `|∇V| ≲ r^{m-1} + K ≲ q^{(m-1)/2}`;
far centres by the hypothesis `|∇V| ≤ K q^{-s}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- The general step from the weighted reduction step and the centre gradient estimate (the patch estimate is the
proved `section5_patch_l2_from_sphere_decay`). -/
theorem section5_main_step_general_of_core (hSW : main_reduced_weighted_statement)
    (hS3C : s3_centre_gradient_statement) : main_step_general_statement := by
  intro hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K hβ hC₆ hK
    σ' s δ₀ hσ'0 hσ'σ hs0 hs hδ₀ hres1 hres2 α₀ p hδp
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
  -- the constants: the weighted reduction step, Prop 5.1 at radius `R₀/2`, the centre gradient estimate (γ₀ := γ), the patch estimate
  have hWx := hSW n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM σ' s hσ'0 hσ'σ hs0 hs
  obtain ⟨CW, hCW, hW5⟩ := hWx
  have hTx := hT51 n hn hd (R₀ / 2) hR2 σ' s 1 δ₀ hσ'0 hs0 hs one_pos hδ₀
  obtain ⟨CT, hCT, hT⟩ := hTx
  have hSx := hS3C hS3 n hn θ hθ hθ1 γ R₀ c₁ (1 + M 0 + M 1) hγ hR₀ hc₁ hc₂
  obtain ⟨C₁, -, hSγ⟩ := hSx
  have hSx2 := hSγ γ le_rfl
  obtain ⟨C₂, hC₂, hS⟩ := hSx2
  have hA5x := section5_patch_l2_from_sphere_decay n hd R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂
  obtain ⟨C5, hC5, hA5⟩ := hA5x
  have hCgx : ∃ Cg : ℝ, Cg = μ⁻¹ * C₆ * ((R₀ / 2) ^ ((β : ℝ) - σ' + 2 * s) +
      2 / k₀ * (R₀ / 2) ^ (0 - σ' + 2 * s)) := ⟨_, rfl⟩
  obtain ⟨Cg, hCg⟩ := hCgx
  have hCg0 : 0 ≤ Cg := by
    have := Real.rpow_pos_of_pos hR2 ((β : ℝ) - σ' + 2 * s)
    have := Real.rpow_pos_of_pos hR2 (0 - σ' + 2 * s)
    rw [hCg]; positivity
  have hXx : ∃ X : ℝ, X = CW * C₆ * (K + 1) + Cg := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := hXx
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hAx : ∃ A : ℝ, A = CT * (2 * 1 * X + 2 * K) * max 1 μ⁻¹ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAx
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hLgx : ∃ Lg : ℝ, Lg = K * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ := hLgx
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  have hLx : ∃ L : ℝ, L = Lg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R₀ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hLx
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCnx : ∃ Cn : ℝ, Cn = 4 * C₂ * (C5 * (A + L) + K * max 1 R₀) := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ := hCnx
  refine ⟨max 1 (max Cn (Lg * max 1 (R₀ / 16)⁻¹)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
    hglip hpkg hvn hgrad
  rw [← hm]
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀) := by
    rw [← hW]; exact hV.continuousOn
  have hVbdW : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀, |V x| ≤ K := by
    intro x hx; rw [← hW] at hx; exact hVbd x hx
  -- the hypothesis in the `q^{-1/2}` form
  have hgrad' : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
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
  -- the weighted reduction step: the μ-divided reduced problem on `ball 0 (R₀/2)`
  have hW5x := hW5 γ hγ β C₆ K k ε hε hC₆ hK hεR16 h hgeom hnorm hquad a Q W hW w V hV hVw hVbd
    hgrad hpkg
  obtain ⟨vb, F, G₁, G₂, hvbf, hred, -, hG1m, hG2m, hwF, hwG1, hG2a, hG2b⟩ := hW5x
  have hsubd : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)) :=
    Measure.restrict_mono Set.sdiff_subset le_rfl
  have hG1ae := hG1m.aestronglyMeasurable.mono_measure hsubd
  have hG2ae := hG2m.aestronglyMeasurable.mono_measure hsubd
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hwG2 := section5_stepsym_G2_weight hR2 hεμ hμ hC₆ hk₀ hk hs0 hs hres1 hres2 G₂ hG2ae
    hG2a hG2b
  have hwG : section5WeightedNorm (ε / μ) hεμ (σ' - 1) s (Metric.ball 0 (R₀ / 2))
      (fun t => G₁ t + G₂ t) ≤ ENNReal.ofReal (1 * X) := by
    refine (section5_weighted_add (n - 1) (ε / μ) hεμ (σ' - 1) s _ ℝ G₁ G₂ hG1ae hG2ae).trans ?_
    rw [one_mul, hX, ENNReal.ofReal_add (by positivity) hCg0, hCg]
    exact add_le_add hwG1 hwG2
  have hwF' : section5WeightedNorm (ε / μ) hεμ σ' s (Metric.ball 0 (R₀ / 2)) F ≤
      ENNReal.ofReal (1 * X) :=
    hwF.trans (ENNReal.ofReal_le_ofReal (by rw [one_mul, hX]; linarith))
  -- Proposition 5.1 for the reduced problem
  have hμγ : 0 < μ * γ := mul_pos hμ hγ
  have hTy := hT (ε / μ) (μ * γ) hεμ hμγ F (fun t => G₁ t + G₂ t) vb hred
    (lt_of_le_of_lt hwF' ENNReal.ofReal_lt_top) (lt_of_le_of_lt hwG ENNReal.ofReal_lt_top)
  obtain ⟨v, hvc, hvw, hvmem, hvlim, hvdec⟩ := hTy
  -- the vertical average `b`: continuity, bound, and `v = b`
  have hbx : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ := hbx
  have hbc : ContinuousOn b (Metric.ball 0 R₀) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbdW
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbdW t ht
  have hvb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2), v t = b t := by
    have hae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))] b := by
      rw [hbdef]; exact hvw.trans hvbf
    exact fun t ht => Measure.eqOn_open_of_ae_eq hae isOpen_ball hvc
      (hbc.mono (ball_subset_ball (by linarith))) ht
  have hv0 : v 0 = b 0 := hvb 0 (mem_ball_self hR2)
  have hb0 : |b 0| ≤ K := hbK 0 (mem_ball_self hR₀)
  have hvK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2), |v t| ≤ K := by
    intro t ht; rw [hvb t ht]; exact hbK t (ball_subset_ball (by linarith) ht)
  -- the outer pointed sphere term `A₀ ≤ 2K` (the Tendsto clause)
  have hA₀ := section5_tg_outer_le hd hR2 (c := v 0) (by rw [hv0]; exact hb0) v hvc hvK hvmem
    hvlim
  -- sphere decay of `b` around `b(0)` (Prop 5.1 clause (iii), `a₀ = min(α₀(μγ), 1)`)
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 4 →
      eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (A * (ε + ρ ^ 2) ^ ((mN : ℝ) / 2)) := by
    intro ρ hρ hρR
    have hx := hvdec ρ hρ (by linarith)
    obtain ⟨-, -, h3⟩ := hx
    have hcongr : eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) =
        eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) := by
      rw [hv0]
      refine eLpNorm_congr_ae ?_
      filter_upwards [section5_sphere_ae_mem_ball (n - 1) hd hρ (by linarith : ρ < R₀ / 2)]
        with t ht
      rw [hvb t ht]
    rw [hcongr, hA, hmN]
    refine le_trans ?_ (section5_tg_decay_arith hCT.le zero_le_one hX0 hK hε hμ hm0.le hm1 hwF' hwG
      hA₀)
    rw [hm]
    exact h3 hpa hδp
  -- vertical deviation from `b`
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 4), ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
        (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) - b t| ≤
        L * (ε + ‖t‖ ^ 2) ^ ((mN : ℝ) / 2) := by
    rw [hbdef, hL, hmN]
    exact section5_ts_vertical_dev hR₀ hc₁ hc₂ hε hεR16 hLg0 hm0.le hm1 a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x (by rw [hW]; exact hx)).differentiableAt
        (hWo.mem_nhds (by rw [hW]; exact hx))) hVcW hVbdW hgrad'
  -- the patch estimate (centre value `b(0)`) and the second the centre gradient estimate estimate at the small centres
  have hA5y := hA5 mN hmN1 ε A L (b 0) a Q (fun i => (h i).val) V b hε hεR16 hA0 hL0 hgeom hVcW
    (hbc.mono (ball_subset_ball (by linarith))) hvert hdecay
  have hglip' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
        |g i t - g i t'| ≤ K * ‖t - t'‖ :=
    fun i t ht t' ht' => hglip i t (ball_subset_ball (by linarith) ht) t'
      (ball_subset_ball (by linarith) ht')
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 16),
      ‖fderiv ℝ V x₀‖ ≤ Cn * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by
    intro x₀ hx₀
    have hav := hA5y x₀ hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hS1 := hS ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK hsol hV
      hVw hVbd hg0 hgθ hglip' x₀ hx₀ (b 0)
      (C5 * (A + L) * section3Scale ε (Q (x₀ - a)).fst ^ (mN : ℝ)) (by positivity) hav
    have hN2 := section5_tg_patch_sub hR₀ hε hεR16 hx₀
    have hG := hS1.2 (fun x hx => hvn x (hN2 hx))
    rw [hmN] at hG
    have hξ : ‖(Q (x₀ - a)).fst‖ < R₀ / 16 := by
      have := hx₀.2.2.2.2; rwa [sub_zero] at this
    have hleg := section5_legal_small_gap_scale (n - 1) R₀ ε (Q (x₀ - a)).fst hR₀ hε hεR16
      (by linarith)
    have hrR : section3Scale ε (Q (x₀ - a)).fst ≤ R₀ := by
      linarith [norm_nonneg (Q (x₀ - a)).fst]
    rw [hCn]
    exact section5_stepsym_near_arith hε (Q (x₀ - a)).fst hC₂.le (by positivity) hK hrR hm0.le
      hm1 hG
  exact section5_stepsym_assemble hR₀ hε hm0.le hm1 a Q _ V hgrad' hsmall hLg0 (le_max_right _ _)

end PaperFormalization.Internal

end
