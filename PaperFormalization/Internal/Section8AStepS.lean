module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5UHThinSymmetricSphere
public import PaperFormalization.Internal.Section5UHPatchDecay
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.GapDomainBasic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Section 8: the abstract symmetric improvement step

Copy of the proof of `section5_main_step_symmetric_of_core` (`Section5MainStepSymCore`) in which the two uses of
the constant-γ Robin problem are replaced by the abstract interfaces of the contract:
* The centre-gradient call (`hsol`, `hg0`, `hgθ`, `hglip` and its constants; `section5_s3_centre_gradient`) by the centre-gradient property
  `A52.s8CentreGradient` (first estimate, centre value `0`; a possibly negative `C₁` is replaced by `max C₁ 0`);
* The weighted reduced-input call (`section5_main_reduced_weighted`) and the `G̃₂` weight step (`hpkg`, `hnorm`, `hquad`, `k`) by the weighted reduced input
  `A52.s8WeightedInput` with zero shift (forcing `F, G` with weighted norms `≤ X`).
The rest is verbatim: Proposition 5.1 clause (i) at radius `R₀/2` (sphere means vanish by oddness), the patch `L²` estimate
(`section5_patch_l2_from_sphere_decay`) with the vertical deviation `section5_ts_vertical_dev`, the near-centre
arithmetic and the near/far assembly of `Section5MainStepSymArith`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section5
open PaperFormalization.Internal.A52

/-- The abstract symmetric step (copy of `section5_main_step_symmetric_of_core` with the centre-gradient estimate replaced by
`s8CentreGradient` and the weighted reduced input by `s8WeightedInput`). -/
theorem section8_step_symmetric : A52.s8_step_symmetric_statement := by
  intro hT51 n hn μ R₀ c₁ M hμ hR₀ hc₁ hM γbar K C₁ _C₂ X _L₀ hγ hK hX0 _hL₀ σ' s δ hσ'0 _hσ'1
    hs0 hs hδ α p hδp
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  have hR2 : (0 : ℝ) < R₀ / 2 := by positivity
  have hα0 : 0 < α := section5_stepsym_alpha_pos (by exact_mod_cast hn) (mul_pos hμ hγ)
  have hp0 : 0 < p := by show 0 < 1 + σ' - 2 * s; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min α 1) p := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min (lt_min hα0 one_pos) hp0
  have hm1 : m ≤ 1 := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨mN, hmN⟩ : ∃ mN : ℝ≥0, (mN : ℝ) = m := ⟨⟨m, hm0.le⟩, rfl⟩
  have hmN1 : mN ≤ 1 := by rw [← NNReal.coe_le_coe, hmN, NNReal.coe_one]; exact hm1
  have hpa : p ≠ min α 1 := by
    intro hpa; rw [hpa, sub_self, abs_zero] at hδp; linarith
  -- the constants: Prop 5.1 at radius `R₀/2`, the patch `L²` estimate (the constants of the centre-gradient estimate and the weighted input are now `C₁`, `X`)
  obtain ⟨CT, hCT, hT⟩ := hT51 n hn hd (R₀ / 2) hR2 σ' s δ 1 hσ'0 hs0 hs hδ one_pos
  obtain ⟨C5, hC5, hA5⟩ :=
    section5_patch_l2_from_sphere_decay n hd R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = CT * (2 * 1 * X + 2 * K) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = K * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Lg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R₀ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = 4 * max C₁ 0 * (C5 * (A + L) + K * max 1 R₀) := ⟨_, rfl⟩
  refine ⟨max 1 (max Cn (Lg * max 1 (R₀ / 16)⁻¹)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε hε _hεR4 hεR16 h hgeom a Q V hV hVbd hCG hWI j heven hodd hgrad
  rw [← hm]
  have hWo : IsOpen (section3GapSet Set.univ a Q ε R₀ h 0 R₀) :=
    section3_gap_set_isOpen a Q ε R₀ h fun i => (hgeom.1 i).2.2.continuousOn
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R₀ h 0 R₀) := hV.continuousOn
  -- the hypothesis in the `q^{-1/2}` form
  have hgrad' : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hξ : ‖(Q (x - a)).fst‖ < R₀ / 2 := by
      have := hx.2.2.2.2; rwa [sub_zero] at this
    have hD : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
    have hDX : ε + ‖(Q (x - a)).fst‖ ^ 2 ≤ R₀ ^ 2 := by
      nlinarith [norm_nonneg (Q (x - a)).fst, mul_self_lt_mul_self (norm_nonneg (Q (x - a)).fst) hξ]
    rw [hLg]
    exact (hgrad x hx).trans (section5_stepsym_grad_half hK hD hDX hs0 hs)
  -- the weighted reduced input (replaces the weighted reduced input of Section 5 and the `G̃₂` weight): the μ-divided reduced problem
  obtain ⟨hγ', vb, F, G, hvbf, hred, -, -, hwF, hwG⟩ := hWI
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hwF' : section5WeightedNorm (ε / μ) hεμ σ' s (Metric.ball 0 (R₀ / 2)) F ≤
      ENNReal.ofReal (1 * X) := by
    rw [one_mul]; exact hwF
  have hwG' : section5WeightedNorm (ε / μ) hεμ (σ' - 1) s (Metric.ball 0 (R₀ / 2)) G ≤
      ENNReal.ofReal (1 * X) := by
    rw [one_mul]; exact hwG
  -- Proposition 5.1 for the reduced problem
  have hμγ : 0 < μ * γbar := mul_pos hμ hγ'
  obtain ⟨v, hvc, hvw, hvmem, hvlim, hvdec⟩ := hT (ε / μ) (μ * γbar) hεμ hμγ F G vb hred
    (lt_of_le_of_lt hwF' ENNReal.ofReal_lt_top) (lt_of_le_of_lt hwG' ENNReal.ofReal_lt_top)
  -- the vertical average `b`: continuity, bound, oddness, and `v = b`
  obtain ⟨b, hbdef⟩ : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  have hbc : ContinuousOn b (Metric.ball 0 R₀) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbd
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbd t ht
  have hbodd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      b (section5ReflE j t) = -b t := by
    intro t ht; rw [hbdef]
    exact section5_ts_b_odd hε hc₁ a Q hgeom V j heven hodd t ht
  have hvb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2), v t = b t := by
    have hae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2))] b := by
      refine hvw.trans (hvbf.trans (Filter.Eventually.of_forall fun t => ?_))
      simp only [hbdef, sub_zero]
    exact fun t ht => Measure.eqOn_open_of_ae_eq hae isOpen_ball hvc
      (hbc.mono (ball_subset_ball (by linarith))) ht
  -- sphere decay of `b` (Prop 5.1 clause (i); the sphere means vanish by oddness)
  have hsd := section5_ts_sphere_decay hd hR2 hK v b hvc hvb
    (fun t ht => hbK t (ball_subset_ball (by linarith) ht)) j
    (fun t ht => hbodd t (ball_subset_ball (by linarith) ht)) hvmem hvlim _ (e := m)
    (fun R' hR' hR'lt => by
      have hdx := hvdec R' hR' hR'lt
      obtain ⟨h1, -, -⟩ := hdx
      have h2 := h1 hpa hδp
      rw [hm]
      exact h2)
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 4 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (A * (ε + ρ ^ 2) ^ ((mN : ℝ) / 2)) := by
    intro ρ hρ hρR
    rw [hA, hmN]
    exact (hsd ρ hρ (by linarith)).trans (section5_ts_decay_arith hCT.le zero_le_one hX0 hK hρ
      (by linarith [sq_nonneg ρ] : ρ ^ 2 ≤ ε + ρ ^ 2) hm0.le hwF' hwG')
  -- vertical deviation from `b`
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 4), ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t +
        (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) - b t| ≤
        L * (ε + ‖t‖ ^ 2) ^ ((mN : ℝ) / 2) := by
    rw [hbdef, hL, hmN]
    exact section5_ts_vertical_dev hR₀ hc₁ hc₂ hε hεR16 hLg0 hm0.le hm1 a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x hx).differentiableAt (hWo.mem_nhds hx))
      hVcW hVbd hgrad'
  -- the patch `L²` estimate and the first centre-gradient estimate at the small centres
  have hA5y := hA5 mN hmN1 ε A L 0 a Q h V b hε hεR16 hA0 hL0 hgeom hVcW
    (hbc.mono (ball_subset_ball (by linarith))) hvert hdecay
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 16),
      ‖fderiv ℝ V x₀‖ ≤ Cn * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by
    intro x₀ hx₀
    have hav := hA5y x₀ hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hS1 := hCG x₀ hx₀ 0 (C5 * (A + L) * section3Scale ε (Q (x₀ - a)).fst ^ (mN : ℝ))
      (by positivity) hav
    have hG := hS1.1 rfl
    have hG' : ‖fderiv ℝ V x₀‖ ≤ max C₁ 0 * (C5 * (A + L) * section3Scale ε (Q (x₀ - a)).fst ^ (mN : ℝ) /
        section3Scale ε (Q (x₀ - a)).fst + K) :=
      hG.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [hmN] at hG'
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
