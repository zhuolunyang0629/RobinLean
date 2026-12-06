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
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5UHStatementsA2
public import PaperFormalization.Internal.Section5UHVertical
public import PaperFormalization.Internal.Section6MainStatements2
public import PaperFormalization.Internal.Section6MainCrit2Iter
public import PaperFormalization.Internal.Section6MainCrit2Reduced
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! # Critical case for Theorem 1.4: `main_critical_general2_statement` from the nodes

Adapted from `section5_main_critical_symmetric_of_nodes` (no symmetry, `n = 2`). `μγ = 1`,
`τ = 1/(N+2)`, `2τ ≤ σ`. `N + 1` general steps with the vertical bound (`section6_crit2_iter`) give
`|∇V| ≤ K_N q^{−τ/2}`; the weighted reduced step at `(2τ, τ/2)`; the pointed reduced critical split
(`section6_crit2_reduced`: Dirichlet existence, Proposition 6.2 (i)/(ii), `section5_zero_boundary_scaled_bound`); the clamped
profile `Φ(ρ) = max 0 (CΦ ρ (1 + κ log(R₀/ρ)))` for `‖b − b(0)‖_{S_ρ}`; `section5_patch_l2_from_profile` with `β = 1` and centre value
`b(0)`; the second Section 3 centre gradient estimate at the small centres, with the vertical bound on `N₂ ⊆ Ω_{3R₀/8}`;
far centres from `K_N q^{−τ/2}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- Critical case from the general step, the weighted reduced step, the patch `L²` bound, the centre gradient estimate, the zero-boundary bound and Dirichlet existence. -/
theorem section6_main_critical_general2_of_nodes (hSG : main_step_general_statement)
    (hSW : main_reduced_weighted_statement) (hA5G : patch_l2_from_profile_statement)
    (hS3C : s3_centre_gradient_statement) (hZB : section5_zero_boundary_scaled_bound_statement)
    (hDIR : reduced_dirichlet_exists_statement) : main_critical_general2_statement := by
  intro hT51 hP62 hS3 hGT n hn hn₂ μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ hθ1 hM γ hγ β C₆ K hβ
    hC₆ hK hμγ
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  have hR2 : (0 : ℝ) < R₀ / 2 := by positivity
  -- `N + 1` general steps: `|∇V| ≤ K_N q^{−τ/2}`
  have hit := section6_crit2_iter hSG hT51 hS3 hGT n hn hn₂ μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀
    hθ hθ1 hM γ hγ β C₆ K hβ hC₆ hK hμγ
  obtain ⟨τ, KN, hτ0, hτσ2, hτ1, hKN, hBN⟩ := hit
  -- constants of the steps
  have hWx := hSW n hn μ R₀ c₁ σ M hμ hR₀ hσ hσ1 hc₁ hM (2 * τ) (τ / 2) (by positivity) hτσ2
    (by positivity) (by linarith)
  obtain ⟨CW, hCW, hW5⟩ := hWx
  have hRx := section6_crit2_reduced hP62 hZB hDIR n hn hn₂ hd (R₀ / 2) hR2 τ hτ0 hτ1
  obtain ⟨CT1, CT2, CZ, hCT1, hCT2, hCZ, hRed⟩ := hRx
  have hSx := hS3C hS3 n hn θ hθ hθ1 γ R₀ c₁ (1 + M 0 + M 1) hγ hR₀ hc₁ hc₂
  obtain ⟨C₁, -, hSγ⟩ := hSx
  have hSx2 := hSγ γ le_rfl
  obtain ⟨C₂, hC₂, hS⟩ := hSx2
  have hA2x := section5_vertical_derivative_bound hS3 hGT n hn θ hθ hθ1 γ R₀ c₁ (1 + M 0 + M 1)
    hγ hR₀ hc₁ hc₂
  obtain ⟨CA, -, hA2⟩ := hA2x
  have hK''x : ∃ K'' : ℝ, K'' = max K (CA * K) := ⟨_, rfl⟩
  obtain ⟨K'', hK''⟩ := hK''x
  have hKK'' : K ≤ K'' := by rw [hK'']; exact le_max_left _ _
  have hCAK'' : CA * K ≤ K'' := by rw [hK'']; exact le_max_right _ _
  have hK''0 : 0 ≤ K'' := hK.trans hKK''
  have hA5x := hA5G n hd R₀ c₁ (1 + M 0 + M 1) hR₀ hc₁ hc₂
  obtain ⟨C5, hC5, hA5⟩ := hA5x
  have hK'x : ∃ K' : ℝ, K' = max K KN := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ := hK'x
  have hKK' : K ≤ K' := by rw [hK']; exact le_max_left _ _
  have hKNK' : KN ≤ K' := by rw [hK']; exact le_max_right _ _
  have hK'0 : 0 ≤ K' := hK.trans hKK'
  have hXx : ∃ X : ℝ, X = CW * C₆ * (K' + 1) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := hXx
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hYx : ∃ Y : ℝ, Y = μ⁻¹ * C₆ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ := hYx
  have hY0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (inv_pos.2 hμ).le hC₆
  have hA₁0 : 0 ≤ CT1 * (2 * X + 2 * K) := by positivity
  have hA₂0 : 0 ≤ CT1 * (2 * (CZ * Y * (R₀ / 2))) := by positivity
  have hB0 : 0 ≤ CT2 * (Y + 2 * (CZ * Y * (R₀ / 2))) := by positivity
  have hCΦx : ∃ CΦ : ℝ, CΦ = CT1 * (2 * X + 2 * K) + CT1 * (2 * (CZ * Y * (R₀ / 2))) +
      CT2 * (Y + 2 * (CZ * Y * (R₀ / 2))) := ⟨_, rfl⟩
  obtain ⟨CΦ, hCΦ⟩ := hCΦx
  have hCΦ0 : 0 ≤ CΦ := by rw [hCΦ]; positivity
  have hLgx : ∃ Lg : ℝ, Lg = KN * max 1 (R₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ := hLgx
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  have hLx : ∃ L : ℝ, L = Lg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R₀ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hLx
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCnx : ∃ Cn : ℝ, Cn = C₂ * (C5 * (6 * CΦ * (1 + 2 / k₀ * |Real.log (2 * R₀)|) + L) + K'') :=
    ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ := hCnx
  refine ⟨max 1 (max Cn (KN * ((R₀ / 16) ^ 2) ^ (-(τ / 2)))),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd hg0 hgθ
    hglip hpkg
  -- the data: `κ`, `V` on the gap set, the gradient bounds
  have hκx : ∃ κ : ℝ, κ = 1 / k 0 + 1 / k 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ := hκx
  have hκb := section5_crit_kappa hk₀ hk
  rw [← hκ] at hκb
  obtain ⟨hκ0, hκ2⟩ := hκb
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀) := by
    rw [← hW]; exact hV.continuousOn
  have hVbdW : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀, |V x| ≤ K := by
    intro x hx; rw [← hW] at hx; exact hVbd x hx
  have hgrad := hBN ε hε hεR4 hεR16 k hk h hgeom hnorm hquad a Q W hb hl hW g w V hsol hV hVw hVbd
    hg0 hgθ hglip hpkg
  have hgrad' := section5_crit_grad_half hε hεR16 hKN hτ0.le hτ1 a Q (fun i => (h i).val) V hgrad
  rw [← hLg] at hgrad'
  -- weighted reduced step at `(2τ, τ/2)` with `K' = max K K_N`
  have hW5x := hW5 γ hγ β C₆ K' k ε hε hC₆ hK'0 hεR16 h hgeom hnorm hquad a Q W hW w V hV hVw
    (fun x hx => (hVbd x hx).trans hKK')
    (fun x hx => (hgrad x hx).trans (mul_le_mul_of_nonneg_right hKNK'
      (Real.rpow_nonneg (by positivity) _)))
    hpkg
  obtain ⟨vb, F, G₁, G₂, hvbf, hred, -, -, hG2m, hwF, hwG1, -, hG2b⟩ := hW5x
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hsubd : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) \ {0}) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2)) :=
    Measure.restrict_mono Set.sdiff_subset le_rfl
  have hwG2 := section5_crit_G2_weight hR2 hεμ hμ hC₆ hκ0 G₂
    (hG2m.aestronglyMeasurable.mono_measure hsubd) (by rw [hκ]; exact hG2b hμγ)
  rw [← hY] at hwG2
  rw [← hX] at hwF hwG1
  -- the vertical average `b`
  have hbx : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ := hbx
  have hbc : ContinuousOn b (Metric.ball 0 R₀) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbdW
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbdW t ht
  have hvbb : (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict
      (Metric.ball 0 (R₀ / 2))] b := by rw [hbdef]; exact hvbf
  have hsub2 : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2) ⊆ Metric.ball 0 R₀ :=
    ball_subset_ball (by linarith)
  -- the reduced critical split and the clamped profile
  have hdec := hRed (ε / μ) (μ * γ) hεμ (mul_pos hμ hγ) hμγ vb F G₁ G₂ X Y κ K hX0 hY0 hκ0 hK hred
    hG2m hwF hwG1 hwG2 b (hbc.mono hsub2) (fun t ht => hbK t (hsub2 ht)) hvbb
  have hprof := section6_crit2_decay_profile hd hA₁0 hA₂0 hB0 hκ0 b hdec
  have hΦx : ∃ Φ : ℝ → ℝ, Φ = fun ρ => max 0 (CΦ * ρ * (1 + κ * Real.log (R₀ / ρ))) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hΦx
  have hΦ0 : ∀ ρ, 0 ≤ Φ ρ := fun ρ => by rw [hΦ]; exact le_max_left _ _
  have hΦm : MonotoneOn Φ (Set.Ioo 0 (R₀ / 4)) := by
    rw [hΦ]; exact section5_crit_profile_mono hCΦ0 hκ0
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 4 →
      eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (Φ ρ) := by
    rw [hΦ, hCΦ]; exact hprof
  -- vertical deviation (`β = 1`) and the patch `L²` bound
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 4),
      ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
        (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) - b t| ≤
        L * (ε + ‖t‖ ^ 2) ^ (((1 : ℝ≥0) : ℝ) / 2) := by
    rw [hbdef, hL, NNReal.coe_one]
    exact section5_ts_vertical_dev hR₀ hc₁ hc₂ hε hεR16 hLg0 zero_le_one le_rfl a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x (by rw [hW]; exact hx)).differentiableAt
        (hWo.mem_nhds (by rw [hW]; exact hx))) hVcW hVbdW hgrad'
  have hA5y := hA5 1 le_rfl ε L (b 0) Φ a Q (fun i => (h i).val) V b hε hεR16 hL0 hgeom hΦ0 hΦm hVcW
    (hbc.mono (ball_subset_ball (by linarith))) hvert hdecay
  -- the second Section 3 centre gradient estimate at the small centres (vertical bound on `N₂`, constant `K''`)
  have hglip' : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R₀ / 2),
        |g i t - g i t'| ≤ K'' * ‖t - t'‖ :=
    fun i t ht t' ht' => (hglip i t (hsub2 ht) t' (hsub2 ht')).trans
      (mul_le_mul_of_nonneg_right hKK'' (norm_nonneg _))
  have hvn := hA2 γ le_rfl ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K hK
    hsol hV hVw hVbd hg0 hgθ
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 16),
      ‖fderiv ℝ V x₀‖ ≤ Cn * (1 + κ * |Real.log (ε + ‖(Q (x₀ - a)).fst‖ ^ 2)|) := by
    intro x₀ hx₀
    have hav := hA5y x₀ hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hm0 : 0 ≤ C5 * (Φ (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst) +
        L * section3Scale ε (Q (x₀ - a)).fst ^ ((1 : ℝ≥0) : ℝ)) := by
      have := hΦ0 (‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst)
      positivity
    have hS1 := hS ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW g w V K'' hK''0 hsol
      hV hVw (fun x hx => (hVbd x hx).trans hKK'') hg0
      (fun i => (hgθ i).trans (ENNReal.ofReal_le_ofReal hKK'')) hglip' x₀ hx₀ (b 0) _ hm0 hav
    have hN2 := section5_tg_patch_sub hR₀ hε hεR16 hx₀
    have hG := hS1.2 (fun x hx => (hvn x (hN2 hx)).trans hCAK'')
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
    exact section5_crit_near_arith hε (Q (x₀ - a)).fst hleg hC₂.le hC5.le hCΦ0 hL0 hK''0 hκ0 hκ2 hP hG
  have hfin := section5_crit_assemble hR₀ hε hτ0.le hκ0 a Q (fun i => (h i).val) V hgrad hsmall hKN
    (le_max_right (1 : ℝ) _)
  rw [hκ] at hfin
  exact hfin

end PaperFormalization.Internal

end
