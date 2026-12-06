module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5MainStatements3
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section5WeightedBoundsForcing
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5MainIterSymStep
public import PaperFormalization.Internal.Section5MainIterSymIter
public import PaperFormalization.Internal.Section5MainCritArith
public import PaperFormalization.Internal.Section5MainCritNear
public import PaperFormalization.Internal.Section5MainCritReduced
public import PaperFormalization.Internal.Section5MainCritAux
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import PaperFormalization.Internal.Section8StatementsIter
public import PaperFormalization.Internal.Section8CritVSKN
public import PaperFormalization.Internal.Section8CritVSStep

/-! # CRIT-VS (Section 8): `A52.s8_critical_symmetric_of_nodes_statement`

`μγ̄ = 1`, `τ = 1/(N+1) ≤ σ/2`. `N` abstract steps (STEPW-S, ASTEP-S over S3CV, GSV) give `|∇V| ≤ K_N q^{−τ/2}`;
STEPW-SC at `(2τ, τ/2)` (split forcing `G₁` weighted, `|G₂| ≤ μ⁻¹ κ₂ |t|`); the reduced critical split
(`section5_crit_reduced`); the clamped profile; A5G with `β = 1`; the first S3CV estimate at the small centres;
far centres from `K_N q^{−τ/2}`. Copy of `section5_main_critical_symmetric_of_nodes`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

/-- CRIT-VS from STEPW-S, STEPW-SC, ASTEP-S, S3CV, GSV, DIR, the zero-boundary bound and A5G. -/
theorem section8_critical_symmetric_of_nodes : A52.s8_critical_symmetric_of_nodes_statement := by
  intro hSW hSWC hAS hS3C hGS hDIR hZB hA5G hT51 hD27 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ
    hθ1 hM γ₀ γbar β C₆ K hγ₀ hγ hβ hC₆ hK hμγ
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  have hR2 : (0 : ℝ) < R₀ / 2 := by positivity
  obtain ⟨τ, KN, hτ0, hτσ2, hτ1, hKN, hBN⟩ := s8critvs_kn hSW hAS hS3C hGS hT51 hD27 n hn μ R₀ c₁ k₀ σ θ
    M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ₀ γbar β C₆ K hγ₀ hγ hβ hC₆ hK hμγ
  have hRx := section5_crit_reduced hT51 hZB hDIR n hn hd (R₀ / 2) hR2 τ hτ0 hτ1.le
  obtain ⟨CT1, CT2, CZ, hCT1, hCT2, hCZ, hRed⟩ := hRx
  have hSx := hS3C hD27 n hn θ hθ hθ1 γ₀ K R₀ c₁ (1 + M 0 + M 1) hγ₀ hR₀ hc₁ hc₂
  obtain ⟨C₁, C₂, hC₁, -, hS⟩ := hSx
  have hA5x := hA5G n hd R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂
  obtain ⟨C5, hC5, hA5⟩ := hA5x
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max (max K KN) (C₆ * (2 / k₀)) := ⟨_, rfl⟩
  have hKK' : K ≤ K' := by rw [hK']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hKNK' : KN ≤ K' := by rw [hK']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hκK' : C₆ * (2 / k₀) ≤ K' := by rw [hK']; exact le_max_right _ _
  have hK'0 : 0 ≤ K' := hK.trans hKK'
  obtain ⟨X, hX0, hWX⟩ := hSWC n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM γ₀ γbar β C₆ K' hγ₀ hβ hC₆ hK'0
    (2 * τ) (τ / 2) (by positivity) hτσ2 (by positivity) (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = μ⁻¹ * C₆ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (inv_pos.2 hμ).le hC₆
  have hA₁0 : 0 ≤ CT1 * (2 * X + 2 * K) := by positivity
  have hA₂0 : 0 ≤ CT1 * (2 * (CZ * Y * (R₀ / 2))) := by positivity
  have hB0 : 0 ≤ CT2 * (Y + 2 * (CZ * Y * (R₀ / 2))) := by positivity
  obtain ⟨CΦ, hCΦ⟩ : ∃ CΦ : ℝ, CΦ = CT1 * (2 * X + 2 * K) + CT1 * (2 * (CZ * Y * (R₀ / 2))) +
      CT2 * (Y + 2 * (CZ * Y * (R₀ / 2))) := ⟨_, rfl⟩
  have hCΦ0 : 0 ≤ CΦ := by rw [hCΦ]; positivity
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = KN * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Lg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R₀ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = C₁ * (C5 * (6 * CΦ * (1 + 2 / k₀ * |Real.log (2 * R₀)|) + L) + K) :=
    ⟨_, rfl⟩
  refine ⟨max 1 (max Cn (KN * ((R₀ / 16) ^ 2) ^ (-(τ / 2)))),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw hVbd hg0
    hgθ hglip hpkg j heven hodd
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / k 0 + 1 / k 1 := ⟨_, rfl⟩
  have hκb := section5_crit_kappa hk₀ hk
  rw [← hκ] at hκb
  obtain ⟨hκ0, hκ2⟩ := hκb
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀) := by
    rw [← hW]; exact hV.continuousOn
  have hVbdW : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀, |V x| ≤ K := by
    intro x hx; rw [← hW] at hx; exact hVbd x hx
  have hgrad := hBN ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW Γ g w V hbond hsol hV hVw
    hVbd hg0 hgθ hglip hpkg j heven hodd
  have hgrad' := section5_crit_grad_half hε hεR16 hKN hτ0.le hτ1.le a Q (fun i => (h i).val) V hgrad
  rw [← hLg] at hgrad'
  -- STEPW-SC at `(2τ, τ/2)` with `K' = max (max K K_N) (C₆ · 2/k₀)`
  have hκ2' : C₆ * κ ≤ K' := (mul_le_mul_of_nonneg_left hκ2 hC₆).trans
    ((le_of_eq (by ring)).trans hκK')
  have hbond' : s8FaceBonding R₀ γ₀ K' Γ := s8critvs_faceBonding_mono hKK' hbond
  have hWI := hWX ε hε hεR16 h hgeom hnorm hquad a Q W hW w V Γ hbond' hV hVw
    (fun x hx => (hVbd x hx).trans hKK')
    (fun x hx => (hgrad x hx).trans (mul_le_mul_of_nonneg_right hKNK'
      (Real.rpow_nonneg (by positivity) _)))
    (C₆ * κ) (mul_nonneg hC₆ hκ0) hκ2' (by rw [hκ]; exact hpkg) j heven hodd
  obtain ⟨_hg, vb, F, G₁, G₂, hvbf, hred, -, -, hG2m, hwF, hwG1, hG2b⟩ := hWI
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hsubd : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)) :=
    Measure.restrict_mono Set.sdiff_subset le_rfl
  have hwG2 := section5_crit_G2_weight hR2 hεμ hμ hC₆ hκ0 G₂
    (hG2m.aestronglyMeasurable.mono_measure hsubd)
    (by filter_upwards [hG2b hμγ] with t ht; exact ht.trans (le_of_eq (by ring)))
  rw [← hY] at hwG2
  have hbx : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ := hbx
  have hbc : ContinuousOn b (Metric.ball 0 R₀) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbdW
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbdW t ht
  have hbodd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      b (section5ReflE j t) = -b t := by
    intro t ht; rw [hbdef]
    exact section5_ts_b_odd hε hc₁ a Q hgeom V j heven
      (fun x hx => hodd x (by rw [hW]; exact hx)) t ht
  have hvbb : (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict
      (Metric.ball 0 (R₀ / 2))] b := by rw [hbdef]; exact hvbf
  have hsub2 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) ⊆ Metric.ball 0 R₀ :=
    ball_subset_ball (by linarith)
  have hdec := hRed (ε / μ) (μ * γbar) hεμ (mul_pos hμ hγ) hμγ vb F G₁ G₂ X Y κ K hX0 hY0 hκ0 hK hred
    hG2m hwF hwG1 hwG2 b j (hbc.mono hsub2) (fun t ht => hbK t (hsub2 ht))
    (fun t ht => hbodd t (hsub2 ht)) hvbb
  have hprof := section5_crit_decay_profile hd hA₁0 hA₂0 hB0 hκ0 b hdec
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun ρ => max 0 (CΦ * ρ * (1 + κ * Real.log (R₀ / ρ))) :=
    ⟨_, rfl⟩
  have hΦ0 : ∀ ρ, 0 ≤ Φ ρ := fun ρ => by rw [hΦ]; exact le_max_left _ _
  have hΦm : MonotoneOn Φ (Set.Ioo 0 (R₀ / 4)) := by
    rw [hΦ]; exact section5_crit_profile_mono hCΦ0 hκ0
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 4 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (Φ ρ) := by
    rw [hΦ, hCΦ]; exact hprof
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 4),
      ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
        (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) - b t| ≤
        L * (ε + ‖t‖ ^ 2) ^ (((1 : ℝ≥0) : ℝ) / 2) := by
    rw [hbdef, hL, NNReal.coe_one]
    exact section5_ts_vertical_dev hR₀ hc₁ hc₂ hε hεR16 hLg0 zero_le_one le_rfl a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x (by rw [hW]; exact hx)).differentiableAt
        (hWo.mem_nhds (by rw [hW]; exact hx))) hVcW hVbdW hgrad'
  have hA5y := hA5 1 le_rfl ε L 0 Φ a Q (fun i => (h i).val) V b hε hεR16 hL0 hgeom hΦ0 hΦm hVcW
    (hbc.mono (ball_subset_ball (by linarith))) hvert hdecay
  have hglip' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
        |g i t - g i t'| ≤ K * ‖t - t'‖ :=
    fun i t ht t' ht' => hglip i t (hsub2 ht) t' (hsub2 ht')
  have hcg := hS ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW Γ g w V K hK hbond hsol hV
    hVw hVbd hg0 hgθ hglip'
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 16),
      ‖fderiv ℝ V x₀‖ ≤ Cn * (1 + κ * |Real.log (ε + ‖(Q (x₀ - a)).fst‖ ^ 2)|) := by
    intro x₀ hx₀
    have hav := hA5y x₀ hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hm0 : 0 ≤ C5 * (Φ (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst) +
        L * section3Scale ε (Q (x₀ - a)).fst ^ ((1 : ℝ≥0) : ℝ)) := by
      have := hΦ0 (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst)
      positivity
    have hG := (hcg x₀ hx₀ 0 _ hm0 hav).1 rfl
    have hξ : ‖(Q (x₀ - a)).fst‖ < R₀ / 16 := by
      have := hx₀.2.2.2.2; rwa [sub_zero] at this
    have hξ2 : ‖(Q (x₀ - a)).fst‖ ≤ R₀ / 2 := by linarith only [hξ, hR₀]
    have hleg := section5_legal_small_gap_scale (n - 1) R₀ ε (Q (x₀ - a)).fst hR₀ hε hεR16 hξ2
    have hP : Φ (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst) ≤
        CΦ * (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst) *
          (1 + κ * Real.log (R₀ / (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst))) := by
      rw [hΦ]
      exact section5_crit_phi_le hCΦ0 hκ0 (by positivity) hleg
    rw [hCn]
    exact section5_crit_near_arith hε (Q (x₀ - a)).fst hleg hC₁.le hC5.le hCΦ0 hL0 hK hκ0 hκ2 hP hG
  have hfin := section5_crit_assemble hR₀ hε hτ0.le hκ0 a Q (fun i => (h i).val) V hgrad hsmall hKN
    (le_max_right (1 : ℝ) _)
  rw [hκ] at hfin
  exact hfin

end PaperFormalization.Internal

end
