module

public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
import PaperFormalization.Internal.Section5ReducedDecayOfInputsRestrict
import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
import PaperFormalization.Internal.Section5ReducedDecayOfInputsVariance
import PaperFormalization.Internal.Section5ReducedReplacement
import PaperFormalization.Internal.Section5WeightedBoundsRestriction
import PaperFormalization.Internal.Section5ScalarCalculusExponents
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two radial recurrences for a reduced solution, from Lemma 5.2, Lemma 5.4 and the scaled Lemma 5.3 bound.

The recurrences are (v1_control_new) and (v2_control) of the source.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- Scalar comparison of the two decay factors. -/
theorem section5_ratio_rpow_le_shifted (ρ R ε a a₀ : ℝ) (hρ : 0 < ρ) (hρR : ρ < R) (hε : 0 < ε)
    (ha₀ : 0 ≤ a₀) (haa : a₀ ≤ a) :
    (ρ / R) ^ a ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a₀ / 2) := by
  have hR : 0 < R := hρ.trans hρR
  have hx : 0 < ρ / R := div_pos hρ hR
  have hx1 : ρ / R ≤ 1 := (div_le_one hR).2 hρR.le
  have h1 : (ρ / R) ^ a ≤ (ρ / R) ^ a₀ := Real.rpow_le_rpow_of_exponent_ge hx hx1 haa
  have h2 : (ρ / R) ^ a₀ = ((ρ / R) ^ 2) ^ (a₀ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have h3 : (ρ / R) ^ 2 ≤ (ε + ρ ^ 2) / (ε + R ^ 2) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hρ.le hρR.le 2
    nlinarith
  calc (ρ / R) ^ a ≤ (ρ / R) ^ a₀ := h1
    _ = ((ρ / R) ^ 2) ^ (a₀ / 2) := h2
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by linarith)

/-- The two radial recurrences for the continuous representative of a reduced solution,
with forcing constant chosen after `n, σ, s` only. -/
theorem section5_reduced_decay_recurrence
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
    ∀ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContinuousOn v (Metric.ball 0 R₀) →
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst →
    ∀ (hd : 1 ≤ n - 1) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R < R₀ →
      let α := (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
      let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
      let M := section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G
      let μρ := section5SphereProbability (n - 1) hd ρ hρ
      let μR := section5SphereProbability (n - 1) hd R hR
      eLpNorm (fun t => v t - average μρ v) 2 μρ ≤
          ENNReal.ofReal ((ρ / R) ^ min α 1) * eLpNorm (fun t => v t - average μR v) 2 μR +
            ENNReal.ofReal K * M * ENNReal.ofReal (R ^ (1 + σ - 2 * s)) ∧
      eLpNorm (fun t => v t - v 0) 2 μρ ≤
          ENNReal.ofReal (((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2)) *
            eLpNorm (fun t => v t - v 0) 2 μR +
            ENNReal.ofReal K * M * ENNReal.ofReal (R ^ (1 + σ - 2 * s)) := by
  intro n hn σ s hσ hs0 hs1
  have hP01' := hP01 n hn σ s hσ hs0 hs1
  obtain ⟨C₁, hC₁, hP⟩ := hP01'
  have hp : 0 < 1 + σ - 2 * s := by linarith
  refine ⟨4 * (2 : ℝ) ^ (1 + σ - 2 * s) * C₁, by positivity, ?_⟩
  intro R₀ ε γ hR₀ hε hγ B F G u hu hF hG v hv hvu hd ρ R hρ hR hρR hRR₀ α α₀ M μρ μR
  -- the decomposition radius
  have hex : ∃ R₁ : ℝ, R < R₁ ∧ R₁ < R₀ ∧ R₁ ≤ 2 * R :=
    ⟨min (2 * R) ((R + R₀) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), min_le_left _ _⟩
  obtain ⟨R₁, hRR₁, hR₁R₀, hR₁2⟩ := hex
  have hR₁0 : 0 < R₁ := hR.trans hRR₁
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₁ ⊆ ball 0 R₀ :=
    ball_subset_ball hR₁R₀.le
  -- restriction and homogeneous replacement
  have hres := section5_reduced_solution_restrict_ball (n - 1) R₀ R₁ ε γ hR₁R₀.le hε hγ u F G hu
  obtain ⟨w, hwu, hw⟩ := hres
  have hrep := section5_reduced_homogeneous_replacement (n - 1) R₁ ε γ hR₁0 hε hγ w F G hw
  obtain ⟨h, z, hwhz, hz10, hh, hz⟩ := hrep
  -- the zero-boundary bound
  have hF₁ := section5_weighted_restrict (n - 1) ε hε σ s _ _ _ F hsub
  have hG₁ := section5_weighted_restrict (n - 1) ε hε (σ - 1) s _ _ _ G hsub
  have hzb := hP ε γ R₁ hε hγ hR₁0 F G z hz10 hz (hF₁.trans_lt hF) (hG₁.trans_lt hG)
  have hKz : eLpNorm (z.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) ⊤
      (volume.restrict (ball 0 R₁)) ≤
        ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s)) :=
    hzb.trans (mul_le_mul_left (mul_le_mul_right (add_le_add hF₁ hG₁) _) _)
  have hMtop : M ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hF, hG⟩).ne
  have hKz_ne : ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop) ENNReal.ofReal_ne_top
  -- homogeneous decay (Lemma 5.2) and zero-mode decay (Lemma 5.4)
  have h52 := hT52 n hn hd R₁ ε γ hR₁0 hε hγ h hh
  obtain ⟨h₁, hh₁c, hh₁ae, -, -, hdec⟩ := h52
  have h54 := hT54 n hn R₁ ε γ hR₁0 hε hγ h hh
  obtain ⟨h₂, hh₂c, hh₂ae, hzm⟩ := h54
  have h12 : Set.EqOn h₁ h₂ (ball 0 R₁) :=
    Measure.eqOn_open_of_ae_eq (hh₁ae.trans hh₂ae.symm) isOpen_ball hh₁c.continuousOn
      hh₂c.continuousOn
  -- the inhomogeneous part is bounded everywhere on `B_{R₁}`
  have hwfst : (w.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (ball 0 R₁)]
      (h.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) + z.val.fst := by
    rw [hwhz]
    change ((h.val + z.val).fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[
      volume.restrict (ball 0 R₁)] _
    rw [WithLp.add_fst]
    exact Lp.coeFn_add _ _
  have hzt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₁, |v x - h₁ x| ≤
      (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s))).toReal := by
    refine section5_abs_le_of_ae_of_continuousOn _ isOpen_ball _
      ((hv.mono hsub).sub hh₁c.continuousOn) _ ENNReal.toReal_nonneg ?_
    have hmeas : AEStronglyMeasurable (z.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₁)) :=
      Lp.aestronglyMeasurable _
    have hess := ae_le_eLpNormEssSup
      (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₁))
      (f := (z.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ))
    rw [← eLpNorm_exponent_top hmeas] at hess
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hvu, hwu, hh₁ae, hwfst, hess]
      with x hx1 hx2 hx3 hx4 hx5
    have h4' : (w.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) x =
        (h.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) x + z.val.fst x := hx4
    have hzx : v x - h₁ x = z.val.fst x := by linarith [hx1, hx2, hx3, h4']
    have h6 := ENNReal.toReal_mono hKz_ne (hx5.trans hKz)
    have h7 : ‖(z.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) x‖ ≤ _ :=
      (toReal_enorm _).symm.trans_le h6
    exact (congrArg abs hzx).trans_le ((Real.norm_eq_abs _).symm.trans_le h7)
  have hforce₀ := section5_recurrence_forcing_le C₁ (1 + σ - 2 * s) R R₁ M hp.le hR hR₁0 hR₁2
  have hforce : 2 * ENNReal.ofReal
        (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s))).toReal +
      2 * ENNReal.ofReal
        (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s))).toReal ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ (1 + σ - 2 * s) * C₁) * M *
        ENNReal.ofReal (R ^ (1 + σ - 2 * s)) :=
    (congrArg (fun y => 2 * y + 2 * y) (ENNReal.ofReal_toReal hKz_ne)).trans_le hforce₀
  have hexK : ∃ K : ℝ,
      K = (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ (1 + σ - 2 * s))).toReal := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ := hexK
  have hzt' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₁, |v x - h₁ x| ≤ K :=
    fun x hx => (hzt x hx).trans_eq hKdef.symm
  have hforce' : 2 * ENNReal.ofReal K + 2 * ENNReal.ofReal K ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ (1 + σ - 2 * s) * C₁) * M *
        ENNReal.ofReal (R ^ (1 + σ - 2 * s)) :=
    (congrArg (fun y => 2 * ENNReal.ofReal y + 2 * ENNReal.ofReal y) hKdef).trans_le hforce
  -- sphere facts
  have hρR₁ : ρ < R₁ := hρR.trans hRR₁
  have hρR₀ : ρ < R₀ := hρR₁.trans hR₁R₀
  haveI : IsProbabilityMeasure μρ := section5_sphere_isProbability (n - 1) hd ρ hρ
  haveI : IsProbabilityMeasure μR := section5_sphere_isProbability (n - 1) hd R hR
  have hvρ : MemLp v 2 μρ := section5_sphere_memLp_of_continuousOn (n - 1) hd hρ hρR₀ v hv
  have hvR : MemLp v 2 μR := section5_sphere_memLp_of_continuousOn (n - 1) hd hR hRR₀ v hv
  have hh₁ρ : MemLp h₁ 2 μρ :=
    section5_sphere_memLp_of_continuousOn (n - 1) hd hρ hρR₁ h₁ hh₁c.continuousOn
  have hh₁R : MemLp h₁ 2 μR :=
    section5_sphere_memLp_of_continuousOn (n - 1) hd hR hRR₁ h₁ hh₁c.continuousOn
  have hbρ : ∀ᵐ x ∂μρ, |v x - h₁ x| ≤ K :=
    (section5_sphere_ae_mem_ball (n - 1) hd hρ hρR₁).mono fun x hx => hzt' x hx
  have hbR : ∀ᵐ x ∂μR, |v x - h₁ x| ≤ K :=
    (section5_sphere_ae_mem_ball (n - 1) hd hR hRR₁).mono fun x hx => hzt' x hx
  have hbR' : ∀ᵐ x ∂μR, |h₁ x - v x| ≤ K := hbR.mono fun x hx => by rwa [abs_sub_comm]
  have h0 : |v 0 - h₁ 0| ≤ K := hzt' 0 (mem_ball_self hR₁0)
  have h0' : |h₁ 0 - v 0| ≤ K := by rwa [abs_sub_comm]
  -- exponents
  have hE01 := section5_exponents n hn γ hγ
  obtain ⟨hα₀pos, hα₀α, hαpos, -⟩ := hE01
  have hα₀α' : α₀ ≤ α := hα₀α
  have hαpos' : 0 < α := hαpos
  have hα₀pos' : 0 < α₀ := hα₀pos
  have ha₀a : min α₀ 1 ≤ min α 1 := min_le_min_right 1 hα₀α'
  have ha₀0 : 0 ≤ min α₀ 1 := le_min hα₀pos'.le zero_le_one
  have ha0 : 0 ≤ min α 1 := le_min hαpos'.le zero_le_one
  have ht0 : 0 ≤ (ρ / R) ^ min α 1 := Real.rpow_nonneg (div_pos hρ hR).le _
  have ht1 : ENNReal.ofReal ((ρ / R) ^ min α 1) ≤ 1 := ENNReal.ofReal_le_one.2
    (Real.rpow_le_one (div_pos hρ hR).le ((div_le_one hR).2 hρR.le) ha0)
  have hq0 : 0 < (ε + ρ ^ 2) / (ε + R ^ 2) := by positivity
  have hq1 : (ε + ρ ^ 2) / (ε + R ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ hρ.le hρR.le 2]
  have hl1 : ENNReal.ofReal (((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.rpow_le_one hq0.le hq1 (by linarith))
  have htl : (ρ / R) ^ min α 1 ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2) :=
    section5_ratio_rpow_le_shifted ρ R ε _ _ hρ hρR hε ha₀0 ha₀a
  -- the homogeneous estimates
  have e3 : eLpNorm (fun x => h₁ x - average μρ h₁) 2 μρ ≤
      ENNReal.ofReal ((ρ / R) ^ min α 1) * eLpNorm (fun x => h₁ x - average μR h₁) 2 μR :=
    hdec ρ R hρ hR hρR hRR₁.le
  have e4 : |average μρ h₂ - h₂ 0| ≤
      ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (α₀ / 2) * |average μR h₂ - h₂ 0| :=
    hzm hd ρ R hρ hR hρR hRR₁
  have hm : |average μρ h₁ - h₁ 0| ≤
      ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (min α₀ 1 / 2) * |average μR h₁ - h₁ 0| := by
    have eρ : average μρ h₁ = average μρ h₂ := average_congr
      ((section5_sphere_ae_mem_ball (n - 1) hd hρ hρR₁).mono fun x hx => h12 hx)
    have eR : average μR h₁ = average μR h₂ := average_congr
      ((section5_sphere_ae_mem_ball (n - 1) hd hR hRR₁).mono fun x hx => h12 hx)
    have e0 : h₁ 0 = h₂ 0 := h12 (mem_ball_self hR₁0)
    simp only [eρ, eR, e0]
    refine e4.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have : min α₀ 1 ≤ α₀ := min_le_left _ _
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
  have f3 := section5_pointed_decay_of_variance (n - 1) hd hρ hR h₁ (h₁ 0) _ _ hh₁ρ hh₁R ht0 htl
    e3 hm
  have e1 := section5_centered_eLpNorm_le_of_bound μρ v h₁ hvρ hh₁ρ K hbρ
  have e2 := section5_centered_eLpNorm_le_of_bound μR h₁ v hh₁R hvR K hbR'
  have f1 := section5_pointed_eLpNorm_le_of_bound μρ v h₁ 0 hvρ.aestronglyMeasurable
    hh₁ρ.aestronglyMeasurable K hbρ h0
  have f2 := section5_pointed_eLpNorm_le_of_bound μR h₁ v 0 hh₁R.aestronglyMeasurable
    hvR.aestronglyMeasurable K hbR' h0'
  exact ⟨section5_ennreal_chain _ _ _ _ _ _ _ e1 e3 e2 ht1 hforce',
    section5_ennreal_chain _ _ _ _ _ _ _ f1 f3 f2 hl1 hforce'⟩

end PaperFormalization.Internal

end
