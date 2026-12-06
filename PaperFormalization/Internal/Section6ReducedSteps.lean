module

public import PaperFormalization.Internal.Section6ZeroModeStatement
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSteps
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds
public import PaperFormalization.Internal.Section6ReducedRecurrence
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsLimit
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5ScalarCalculusExponents
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Section 6: the real pointed recurrence on `(0, R₀]` (interior radii from the recurrence, the outer radius by
the radial `L²` limit), the copy of the pointed half of `section5_reduced_decay_real_steps`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5

/-- The real pointed recurrence on `(0, R₀]` for a two-dimensional reduced solution. -/
theorem section6_reduced_decay_real_steps (hL61 : section6_zero_mode_2d_statement) :
    ∀ (n : ℕ), n = 2 → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
    ∃ K : ℝ, 0 < K ∧ ∀ (R₀ ε γ : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
      ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
    ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
      (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G < (∞ : ℝ≥0∞) →
    ∀ (hd : 1 ≤ n - 1) (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    ContinuousOn v (Metric.ball 0 R₀) →
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst →
    MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) →
    Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability (n - 1) hd 1 zero_lt_one)) (𝓝[<] R₀) (𝓝 0) →
      let α := (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
      let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G).toReal
      ∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        section5_pointedOsc (n - 1) hd v ρ ≤
          (ρ / R) ^ min α 1 * section5_pointedOsc (n - 1) hd v R + K * M * R ^ (1 + σ - 2 * s) := by
  intro n hn2 σ s hσ hs0 hs1
  have hn : 2 ≤ n := hn2.ge
  have hX1 := section6_reduced_decay_recurrence hL61 n hn2 σ s hσ hs0 hs1
  obtain ⟨K, hK, hrec⟩ := hX1
  refine ⟨K, hK, ?_⟩
  intro R₀ ε γ hR₀ hε hγ B F G u hu hF hG hd v hv hvu hvL2 hvT α M
  have hp : 0 < 1 + σ - 2 * s := by linarith
  have hMtop : section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨hF, hG⟩).ne
  have hX2 := section5_exponents n hn γ hγ
  obtain ⟨-, -, hαpos, -⟩ := hX2
  have ha0 : 0 ≤ min α 1 := le_min (le_of_lt hαpos) zero_le_one
  have := section5_sphere_isProbability (n - 1) hd R₀ hR₀
  have hfin : ∀ r (hr : 0 < r), r < R₀ →
      eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd r hr) ≠ ⊤ := by
    intro r hr hrR
    have := section5_sphere_isProbability (n - 1) hd r hr
    have hm := section5_sphere_memLp_of_continuousOn (n - 1) hd hr hrR v hv
    exact (hm.sub (memLp_const _)).eLpNorm_ne_top
  have hfin₀ : eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ≠ ⊤ :=
    (hvL2.sub (memLp_const _)).eLpNorm_ne_top
  -- interior steps
  have hint : ∀ ρ R, 0 < ρ → ρ < R → R < R₀ →
      section5_pointedOsc (n - 1) hd v ρ ≤
          (ρ / R) ^ min α 1 * section5_pointedOsc (n - 1) hd v R + K * M * R ^ (1 + σ - 2 * s) := by
    intro ρ R hρ hρR hRR₀
    have hR : 0 < R := hρ.trans hρR
    have h1 := hrec R₀ ε γ hR₀ hε hγ F G u hu hF hG v hv hvu hd ρ R hρ hR hρR hRR₀
    simp only [section5_pointedOsc, dif_pos hρ, dif_pos hR]
    exact section5_toReal_step _ _ _ _ _ _ (Real.rpow_nonneg (div_pos hρ hR).le _) hK.le
      (Real.rpow_nonneg hR.le _) (hfin R hR hRR₀) hMtop h1
  -- the outer radius
  have hexe : ∃ e : ℝ → ℝ, e = fun r => (eLpNorm (fun θ : EuclideanSpace ℝ (Fin (n - 1)) =>
      v (r • θ) - v (R₀ • θ)) 2 (section5SphereProbability (n - 1) hd 1 zero_lt_one)).toReal :=
    ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ := hexe
  have he : Tendsto e (𝓝[<] R₀) (𝓝 0) := by
    rw [hedef]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvT
    rw [ENNReal.toReal_zero] at h0
    exact h0
  have hout : ∀ R (hR : 0 < R), R < R₀ →
      section5_pointedOsc (n - 1) hd v R ≤ section5_pointedOsc (n - 1) hd v R₀ + 2 * e R := by
    intro R hR hRR₀
    have hX4 := section5_sphere_norms_le_outer (n - 1) hd hR hRR₀ hR₀ v hv hvL2
    obtain ⟨-, h2, h3⟩ := hX4
    simp only [section5_pointedOsc, dif_pos hR, dif_pos hR₀, hedef]
    have h2e : 2 * eLpNorm (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (R • θ) - v (R₀ • θ)) 2
        (section5SphereProbability (n - 1) hd 1 zero_lt_one) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h3
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₀, h2e⟩) h2
    rwa [ENNReal.toReal_add hfin₀ h2e, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hcR : ContinuousAt (fun R : ℝ => K * M * R ^ (1 + σ - 2 * s)) R₀ :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
  intro ρ R hρ hρR hRR₀
  have hcases := hRR₀.lt_or_eq
  rcases hcases with hlt | hEq
  · exact hint ρ R hρ hρR hlt
  · rw [hEq]
    refine section5_le_of_left_limit R₀ ρ _ _ (hρR.trans_eq hEq)
      (fun R' => (ρ / R') ^ min α 1)
      (fun R' => K * M * R' ^ (1 + σ - 2 * s)) e ?_ hcR he ?_
    · exact (continuousAt_const.div continuousAt_id hR₀.ne').rpow_const (Or.inr ha0)
    · intro R' hρR' hR'
      have hR'0 : 0 < R' := hρ.trans hρR'
      refine (hint ρ R' hρ hρR' hR').trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_left (hout R' hR'0 hR') (Real.rpow_nonneg (by positivity) _)

end PaperFormalization.Internal

end
