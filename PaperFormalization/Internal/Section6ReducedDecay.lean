module

public import PaperFormalization.Internal.Section6ReducedStatement
public import PaperFormalization.Internal.Section6ZeroModeStatement
public import PaperFormalization.Internal.Section6ReducedSteps
public import PaperFormalization.Internal.Section5ReducedDecayOfInputs
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSteps
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5RadialTrace
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimInterval
public import PaperFormalization.Internal.Section5IterationPower
public import PaperFormalization.Internal.Section5IterationResonance
public import PaperFormalization.Internal.Section5ScalarCalculusExponents
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Proposition 6.2 (gap-controlled form) from Lemma 6.1

Proposition 6.2 in its repaired form: the nonresonance gap `δ` is chosen before `C`. Route: the pointed recurrence
`w₀(ρ) ≤ (ρ / R) ^ a w₀(R) + K M R ^ p` (`section6_reduced_decay_real_steps`), then `section5_power_iteration`
(gap `δ`, branch (i)) and `section5_resonance_iteration` (branch (ii), `p = a`). The continuous representative is
the input-free one-dimensional `section5_a01_interval_continuous_representative`, completed on the boundary
sphere by `section5_continuous_h1_radial_trace`. Lemma 6.1 is the only premise.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5

/-- Candidate Proposition 6.2 (gap-controlled form) from candidate Lemma 6.1 (input-free). -/
theorem section6_reduced_decay_2d_of_l61 (hL61 : section6_zero_mode_2d_statement) :
    section6_reduced_decay_2d_gap_controlled_statement := by
  intro n hn2 hd R₀ hR₀ σ s δ hσ hs0 hs1 hδ
  have hn : 2 ≤ n := hn2.ge
  have hX1 := section6_reduced_decay_real_steps hL61 n hn2 σ s hσ hs0 hs1
  obtain ⟨K, hK, hsteps⟩ := hX1
  have hp : 0 < 1 + σ - 2 * s := by linarith
  have hX2 := section5_power_iteration R₀ (1 + σ - 2 * s) δ hR₀ hp hδ
  obtain ⟨C₁, hC₁, hpow⟩ := hX2
  have hX3 := section5_resonance_iteration R₀ hR₀
  obtain ⟨C₂, hC₂, hres⟩ := hX3
  refine ⟨(C₁ + C₂) * (K + 1), by positivity, ?_⟩
  intro ε γ hε hγ α a p B F G u hu hF hG
  have hX5 : ∃ v₀ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContinuousOn v₀ (Metric.ball 0 R₀) ∧
      v₀ =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst := by
    subst hn2
    exact section5_a01_interval_continuous_representative R₀ u
  obtain ⟨v₀, hv₀c, hv₀ae⟩ := hX5
  have hX6 :=
    section5_continuous_h1_radial_trace (n - 1) hd R₀ hR₀ u v₀ hv₀c hv₀ae
  obtain ⟨v, hvv₀, hvL2, hvT⟩ := hX6
  have hvc : ContinuousOn v (Metric.ball 0 R₀) := hv₀c.congr hvv₀
  have hvv : v =ᵐ[volume.restrict (Metric.ball 0 R₀)] v₀ :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => hvv₀ hx
  have hvae : v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst :=
    Filter.EventuallyEq.trans hvv hv₀ae
  refine ⟨v, hvc, hvae, hvL2, hvT, ?_⟩
  intro M μ₀ A₀ R hR hRR₀ μR w₀
  have hstep := hsteps R₀ ε γ hR₀ hε hγ F G u hu hF hG hd v hvc hvae hvL2 hvT
  have hX8 := section5_exponents n hn γ hγ
  obtain ⟨-, -, hαpos, -⟩ := hX8
  have ha0 : 0 ≤ a := le_min (le_of_lt hαpos) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hMtop : M ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hF, hG⟩).ne
  have hKM : 0 ≤ K * M.toReal := mul_nonneg hK.le ENNReal.toReal_nonneg
  have hRR₀' : R < R₀ := by linarith
  have := section5_sphere_isProbability (n - 1) hd R hR
  have := section5_sphere_isProbability (n - 1) hd R₀ hR₀
  have hvR := section5_sphere_memLp_of_continuousOn (n - 1) hd hR hRR₀' v hvc
  have hvR₀ : MemLp (fun t => v t - v 0) 2 μR := hvR.sub (memLp_const _)
  have hw₀ : w₀ = ENNReal.ofReal (section5_pointedOsc (n - 1) hd v R) := by
    unfold section5_pointedOsc
    rw [dif_pos hR]
    exact (ENNReal.ofReal_toReal hvR₀.eLpNorm_ne_top).symm
  have hA₀ : A₀.toReal = section5_pointedOsc (n - 1) hd v R₀ := by
    unfold section5_pointedOsc
    rw [dif_pos hR₀]
  have hA₀m : MemLp (fun t => v t - v 0) 2 μ₀ := hvL2.sub (memLp_const _)
  have hA₀top : A₀ ≠ ⊤ := hA₀m.eLpNorm_ne_top
  have hnn₀ := fun r (_ : 0 < r) (_ : r ≤ R₀) => section5_pointedOsc_nonneg (n - 1) hd v r
  have hw₀top : w₀ ≠ ⊤ := by rw [hw₀]; exact ENNReal.ofReal_ne_top
  have hw₀r : w₀.toReal = section5_pointedOsc (n - 1) hd v R := by
    rw [hw₀, ENNReal.toReal_ofReal (section5_pointedOsc_nonneg _ _ _ _)]
  refine ⟨fun _ hgap => ?_, fun hpa => ?_⟩
  · have h := hpow a (K * M.toReal) (section5_pointedOsc (n - 1) hd v) ha0 ha1 hKM hgap hnn₀
      hstep R hR hRR₀
    refine section5_ennreal_bound_of_real w₀ M A₀ hw₀top hMtop hA₀top C₁ _ K _ hC₁.le hK.le
      (Real.rpow_nonneg hR.le _) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · exact hw₀r.trans_le (h.trans_eq (congrArg
        (fun x => C₁ * (K * M.toReal + x) * R ^ min a p) hA₀.symm))
  · have hstep' : ∀ ρ R', 0 < ρ → ρ < R' → R' ≤ R₀ →
        section5_pointedOsc (n - 1) hd v ρ ≤
          (ρ / R') ^ a * section5_pointedOsc (n - 1) hd v R' + K * M.toReal * R' ^ a := by
      intro ρ R' hρ hρR' hR'
      have hpa' : 1 + σ - 2 * s = a := hpa
      exact (hstep ρ R' hρ hρR' hR').trans_eq (congrArg (fun x => (ρ / R') ^ a *
        section5_pointedOsc (n - 1) hd v R' + K * M.toReal * R' ^ x) hpa')
    have h := hres a (K * M.toReal) (section5_pointedOsc (n - 1) hd v) ha0 ha1 hKM hnn₀
      hstep' R hR hRR₀
    have hlog : 0 ≤ Real.log (R₀ / R) :=
      Real.log_nonneg ((one_le_div hR).2 hRR₀'.le)
    refine section5_ennreal_bound_of_real w₀ M A₀ hw₀top hMtop hA₀top C₂ _ K _ hC₂.le hK.le
      (mul_nonneg (Real.rpow_nonneg hR.le _) hlog) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hmin : min a p = a := by rw [hpa, min_self]
      exact hw₀r.trans_le (h.trans_eq (by
        rw [hmin, ← hA₀]
        ring))

end PaperFormalization.Internal

end
