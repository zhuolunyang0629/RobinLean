module

public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
import PaperFormalization.Internal.Section5ReducedDecayRecurrence
import PaperFormalization.Internal.Section5ReducedDecayOfInputsLimit
import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
import PaperFormalization.Internal.Section5ScalarCalculusExponents
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real-valued recurrences on `(0, R₀]` for the centred and pointed sphere oscillations (used in the decay estimate).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- The real centred sphere oscillation `r ↦ ‖v - ⨍_{S_r} v‖_{L²(S_r)}` (zero for `r ≤ 0`). -/
noncomputable def section5_centeredOsc (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) : ℝ :=
  if hr : 0 < r then
    (eLpNorm (fun t => v t - average (section5SphereProbability d hd r hr) v) 2
      (section5SphereProbability d hd r hr)).toReal
  else 0

/-- The real pointed sphere oscillation `r ↦ ‖v - v(0)‖_{L²(S_r)}` (zero for `r ≤ 0`). -/
noncomputable def section5_pointedOsc (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) : ℝ :=
  if hr : 0 < r then
    (eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability d hd r hr)).toReal
  else 0

/-- The centred oscillation is nonnegative. -/
theorem section5_centeredOsc_nonneg (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) : 0 ≤ section5_centeredOsc d hd v r := by
  unfold section5_centeredOsc
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The pointed oscillation is nonnegative. -/
theorem section5_pointedOsc_nonneg (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) : 0 ≤ section5_pointedOsc d hd v r := by
  unfold section5_pointedOsc
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Real form of an `ENNReal` recurrence step. -/
theorem section5_toReal_step (x y M : ℝ≥0∞) (t K X : ℝ) (ht : 0 ≤ t) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hy : y ≠ ⊤) (hM : M ≠ ⊤)
    (h : x ≤ ENNReal.ofReal t * y + ENNReal.ofReal K * M * ENNReal.ofReal X) :
    x.toReal ≤ t * y.toReal + K * M.toReal * X := by
  have h1 : ENNReal.ofReal t * y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy
  have h2 : ENNReal.ofReal K * M * ENNReal.ofReal X ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) h
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hX] at this

/-- The real recurrences on `(0, R₀]` (interior radii from the sphere recurrences, the outer radius by the radial
`L²` limit). -/
theorem section5_reduced_decay_real_steps
    (hT52 : section5_homogeneous_decay_statement) (hT54 : section5_zero_mode_statement)
    (hP01 : section5_zero_boundary_scaled_bound_statement) :
    ∀ (n : ℕ), 2 ≤ n → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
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
      let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
      let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G).toReal
      (∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        section5_centeredOsc (n - 1) hd v ρ ≤
          (ρ / R) ^ min α 1 * section5_centeredOsc (n - 1) hd v R +
            K * M * R ^ (1 + σ - 2 * s)) ∧
      (∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        section5_pointedOsc (n - 1) hd v ρ ≤
          ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2) * section5_pointedOsc (n - 1) hd v R +
            K * M * R ^ (1 + σ - 2 * s)) := by
  intro n hn σ s hσ hs0 hs1
  have hX1 := section5_reduced_decay_recurrence hT52 hT54 hP01 n hn σ s hσ hs0 hs1
  obtain ⟨K, hK, hrec⟩ := hX1
  refine ⟨K, hK, ?_⟩
  intro R₀ ε γ hR₀ hε hγ B F G u hu hF hG hd v hv hvu hvL2 hvT α α₀ M
  have hp : 0 < 1 + σ - 2 * s := by linarith
  have hMtop : section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨hF, hG⟩).ne
  have hX2 := section5_exponents n hn γ hγ
  obtain ⟨hα₀pos, hα₀α, hαpos, -⟩ := hX2
  have ha0 : 0 ≤ min α 1 := le_min (le_of_lt hαpos) zero_le_one
  have ha₀0 : 0 ≤ min α₀ 1 := le_min (le_of_lt hα₀pos) zero_le_one
  haveI := section5_sphere_isProbability (n - 1) hd R₀ hR₀
  -- finiteness of the sphere norms
  have hfin : ∀ r (hr : 0 < r), r < R₀ →
      eLpNorm (fun t => v t - average (section5SphereProbability (n - 1) hd r hr) v) 2
        (section5SphereProbability (n - 1) hd r hr) ≠ ⊤ ∧
      eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd r hr) ≠ ⊤ := by
    intro r hr hrR
    haveI := section5_sphere_isProbability (n - 1) hd r hr
    have hm := section5_sphere_memLp_of_continuousOn (n - 1) hd hr hrR v hv
    exact ⟨(hm.sub (memLp_const _)).eLpNorm_ne_top, (hm.sub (memLp_const _)).eLpNorm_ne_top⟩
  have hfin₀ :
      eLpNorm (fun t => v t - average (section5SphereProbability (n - 1) hd R₀ hR₀) v) 2
        (section5SphereProbability (n - 1) hd R₀ hR₀) ≠ ⊤ ∧
      eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ≠ ⊤ :=
    ⟨(hvL2.sub (memLp_const _)).eLpNorm_ne_top, (hvL2.sub (memLp_const _)).eLpNorm_ne_top⟩
  -- interior steps
  have hint : ∀ ρ R, 0 < ρ → ρ < R → R < R₀ →
      section5_centeredOsc (n - 1) hd v ρ ≤
          (ρ / R) ^ min α 1 * section5_centeredOsc (n - 1) hd v R +
            K * M * R ^ (1 + σ - 2 * s) ∧
      section5_pointedOsc (n - 1) hd v ρ ≤
          ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2) * section5_pointedOsc (n - 1) hd v R +
            K * M * R ^ (1 + σ - 2 * s) := by
    intro ρ R hρ hρR hRR₀
    have hR : 0 < R := hρ.trans hρR
    have hX3 := hrec R₀ ε γ hR₀ hε hγ F G u hu hF hG v hv hvu hd ρ R hρ hR hρR hRR₀
    obtain ⟨h1, h2⟩ := hX3
    simp only [section5_centeredOsc, section5_pointedOsc, dif_pos hρ, dif_pos hR]
    exact ⟨section5_toReal_step _ _ _ _ _ _ (Real.rpow_nonneg (div_pos hρ hR).le _) hK.le
        (Real.rpow_nonneg hR.le _) (hfin R hR hRR₀).1 hMtop h1,
      section5_toReal_step _ _ _ _ _ _ (Real.rpow_nonneg (by positivity) _) hK.le
        (Real.rpow_nonneg hR.le _) (hfin R hR hRR₀).2 hMtop h2⟩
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
      section5_centeredOsc (n - 1) hd v R ≤ section5_centeredOsc (n - 1) hd v R₀ + 2 * e R ∧
      section5_pointedOsc (n - 1) hd v R ≤ section5_pointedOsc (n - 1) hd v R₀ + 2 * e R := by
    intro R hR hRR₀
    have hX4 := section5_sphere_norms_le_outer (n - 1) hd hR hRR₀ hR₀ v hv hvL2
    obtain ⟨h1, h2, h3⟩ := hX4
    simp only [section5_centeredOsc, section5_pointedOsc, dif_pos hR, dif_pos hR₀, hedef]
    have h2e : 2 * eLpNorm (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (R • θ) - v (R₀ • θ)) 2
        (section5SphereProbability (n - 1) hd 1 zero_lt_one) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h3
    constructor
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₀.1, h2e⟩) h1
      rwa [ENNReal.toReal_add hfin₀.1 h2e, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₀.2, h2e⟩) h2
      rwa [ENNReal.toReal_add hfin₀.2 h2e, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hcR : ContinuousAt (fun R : ℝ => K * M * R ^ (1 + σ - 2 * s)) R₀ :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
  refine ⟨fun ρ R hρ hρR hRR₀ => ?_, fun ρ R hρ hρR hRR₀ => ?_⟩
  · have hcases := hRR₀.lt_or_eq
    rcases hcases with hlt | hEq
    · exact (hint ρ R hρ hρR hlt).1
    · rw [hEq]
      refine section5_le_of_left_limit R₀ ρ _ _ (hρR.trans_eq hEq)
        (fun R' => (ρ / R') ^ min α 1)
        (fun R' => K * M * R' ^ (1 + σ - 2 * s)) e ?_ hcR he ?_
      · exact (continuousAt_const.div continuousAt_id hR₀.ne').rpow_const (Or.inr ha0)
      · intro R' hρR' hR'
        have hR'0 : 0 < R' := hρ.trans hρR'
        refine (hint ρ R' hρ hρR' hR').1.trans (add_le_add ?_ le_rfl)
        exact mul_le_mul_of_nonneg_left (hout R' hR'0 hR').1 (Real.rpow_nonneg (by positivity) _)
  · have hcases := hRR₀.lt_or_eq
    rcases hcases with hlt | hEq
    · exact (hint ρ R hρ hρR hlt).2
    · rw [hEq]
      refine section5_le_of_left_limit R₀ ρ _ _ (hρR.trans_eq hEq)
        (fun R' => ((ε + ρ ^ 2) / (ε + R' ^ 2)) ^ (min α₀ 1 / 2))
        (fun R' => K * M * R' ^ (1 + σ - 2 * s)) e ?_ hcR he ?_
      · have hne : ε + R₀ ^ 2 ≠ 0 := by positivity
        exact (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
          hne).rpow_const (Or.inr (by linarith))
      · intro R' hρR' hR'
        have hR'0 : 0 < R' := hρ.trans hρR'
        refine (hint ρ R' hρ hρR' hR').2.trans (add_le_add ?_ le_rfl)
        exact mul_le_mul_of_nonneg_left (hout R' hR'0 hR').2 (Real.rpow_nonneg (by positivity) _)

end PaperFormalization.Internal

end
