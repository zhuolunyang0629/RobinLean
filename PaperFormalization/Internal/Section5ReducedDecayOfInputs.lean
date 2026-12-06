module

public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperFormalization.Internal.Section5ReducedDecayOfInputsSteps
import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
import PaperFormalization.Internal.Section5RadialTrace
import PaperFormalization.Internal.Section5IterationPower
import PaperFormalization.Internal.Section5IterationResonance
import PaperFormalization.Internal.Section5IterationShifted
import PaperFormalization.Internal.Section5ScalarCalculusExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 5.1 (frozen `section5_reduced_decay_gap_controlled`) from Lemma 5.2, Lemma 5.4, the continuous
representative of an inhomogeneous reduced solution and the scaled Lemma 5.3 bound.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- Conversion of a real iteration bound into the frozen `ENNReal` form. -/
theorem section5_ennreal_bound_of_real (x M A : ℝ≥0∞) (hx : x ≠ ⊤) (hM : M ≠ ⊤) (hA : A ≠ ⊤)
    (Ci C K X : ℝ) (hCi : 0 ≤ Ci) (hK : 0 ≤ K) (hX : 0 ≤ X) (hC : Ci * (K + 1) ≤ C)
    (h : x.toReal ≤ Ci * (K * M.toReal + A.toReal) * X) :
    x ≤ ENNReal.ofReal C * (M + A) * ENNReal.ofReal X := by
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := (mul_nonneg hCi (by linarith) : 0 ≤ Ci * (K + 1)).trans hC
  have h1 : Ci * (K * M.toReal + A.toReal) * X ≤ C * (M.toReal + A.toReal) * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    calc Ci * (K * M.toReal + A.toReal) ≤ Ci * ((K + 1) * (M.toReal + A.toReal)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hK hA0]) hCi
      _ = (Ci * (K + 1)) * (M.toReal + A.toReal) := by ring
      _ ≤ C * (M.toReal + A.toReal) := mul_le_mul_of_nonneg_right hC (add_nonneg hM0 hA0)
  calc x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    _ ≤ ENNReal.ofReal (C * (M.toReal + A.toReal) * X) := ENNReal.ofReal_le_ofReal (h.trans h1)
    _ = ENNReal.ofReal C * (M + A) * ENNReal.ofReal X := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC0 (add_nonneg hM0 hA0)), ENNReal.ofReal_mul hC0, ENNReal.ofReal_add hM0 hA0,
        ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hA]

/-- Proposition 5.1 (frozen `section5_reduced_decay_gap_controlled`) from Lemma 5.2, Lemma 5.4,
the continuous-representative statement and the scaled Lemma 5.3 bound. -/
theorem section5_reduced_decay_of_inputs (hT52 : section5_homogeneous_decay_statement)
    (hT54 : section5_zero_mode_statement)
    (hA03 : section5_inhomogeneous_continuous_representative_statement)
    (hP01 : section5_zero_boundary_scaled_bound_statement) :
  ∀ (n : ℕ), 2 ≤ n → ∀ (hd : 1 ≤ n - 1) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (σ s δ δ₀ : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 → 0 < δ → 0 < δ₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  let α := (-((n : ℝ) - 1) +
    Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
  let a := min α 1
  let a₀ := min α₀ 1
  let p := 1 + σ - 2 * s
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G < (∞ : ℝ≥0∞) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContinuousOn v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ∧
    Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability (n - 1) hd 1 zero_lt_one))
      (𝓝[<] R₀) (𝓝 0) ∧
    let M := section5WeightedNorm ε hε σ s (Metric.ball 0 R₀) F +
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R₀) G
    let μ₀ := section5SphereProbability (n - 1) hd R₀ hR₀
    let A := eLpNorm (fun t => v t - average μ₀ v) 2 μ₀
    let A₀ := eLpNorm (fun t => v t - v 0) 2 μ₀
    ∀ (R : ℝ) (hR : 0 < R), R < R₀ / 2 →
      let μR := section5SphereProbability (n - 1) hd R hR
      let w := eLpNorm (fun t => v t - average μR v) 2 μR
      let w₀ := eLpNorm (fun t => v t - v 0) 2 μR
      (p ≠ a → δ ≤ |p - a| → w ≤ ENNReal.ofReal C * (M + A) * ENNReal.ofReal (R ^ min a p)) ∧
      (p = a → w ≤ ENNReal.ofReal C * (M + A) *
        ENNReal.ofReal (R ^ min a p * Real.log (R₀ / R))) ∧
      (p ≠ a₀ → δ₀ ≤ |p - a₀| → w₀ ≤ ENNReal.ofReal C * (M + A₀) *
        ENNReal.ofReal ((ε + R ^ 2) ^ (min a₀ p / 2))) := by
  intro n hn hd R₀ hR₀ σ s δ δ₀ hσ hs0 hs1 hδ hδ₀
  have hX1 :=
    section5_reduced_decay_real_steps hT52 hT54 hP01 n hn σ s hσ hs0 hs1
  obtain ⟨K, hK, hsteps⟩ := hX1
  have hp : 0 < 1 + σ - 2 * s := by linarith
  have hX2 := section5_power_iteration R₀ (1 + σ - 2 * s) δ hR₀ hp hδ
  obtain ⟨C₁, hC₁, hpow⟩ := hX2
  have hX3 := section5_resonance_iteration R₀ hR₀
  obtain ⟨C₂, hC₂, hres⟩ := hX3
  have hX4 := section5_shifted_iteration R₀ (1 + σ - 2 * s) δ₀ hR₀ hp hδ₀
  obtain ⟨C₃, hC₃, hsh⟩ := hX4
  refine ⟨(C₁ + C₂ + C₃) * (K + 1), by positivity, ?_⟩
  intro ε γ hε hγ α α₀ a a₀ p B F G u hu hF hG
  have hX5 :=
    hA03 (n - 1) hd R₀ ε γ σ s hR₀ hε hγ hσ hs0 hs1 u F G hu hF hG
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
  intro M μ₀ A A₀ R hR hRR₀ μR w w₀
  have hX7 := hsteps R₀ ε γ hR₀ hε hγ F G u hu hF hG hd v hvc hvae hvL2 hvT
  obtain ⟨hstep, hstep₀⟩ := hX7
  have hX8 := section5_exponents n hn γ hγ
  obtain ⟨hα₀pos, -, hαpos, -⟩ := hX8
  have ha0 : 0 ≤ a := le_min (le_of_lt hαpos) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have ha₀0 : 0 ≤ a₀ := le_min (le_of_lt hα₀pos) zero_le_one
  have ha₀1 : a₀ ≤ 1 := min_le_right _ _
  have hMtop : M ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hF, hG⟩).ne
  have hKM : 0 ≤ K * M.toReal := mul_nonneg hK.le ENNReal.toReal_nonneg
  have hRR₀' : R < R₀ := by linarith
  haveI := section5_sphere_isProbability (n - 1) hd R hR
  haveI := section5_sphere_isProbability (n - 1) hd R₀ hR₀
  have hvR := section5_sphere_memLp_of_continuousOn (n - 1) hd hR hRR₀' v hvc
  have hvR' : MemLp (fun t => v t - average μR v) 2 μR := hvR.sub (memLp_const _)
  have hvR₀ : MemLp (fun t => v t - v 0) 2 μR := hvR.sub (memLp_const _)
  have hw : w = ENNReal.ofReal (section5_centeredOsc (n - 1) hd v R) := by
    unfold section5_centeredOsc
    rw [dif_pos hR]
    exact (ENNReal.ofReal_toReal hvR'.eLpNorm_ne_top).symm
  have hw₀ : w₀ = ENNReal.ofReal (section5_pointedOsc (n - 1) hd v R) := by
    unfold section5_pointedOsc
    rw [dif_pos hR]
    exact (ENNReal.ofReal_toReal hvR₀.eLpNorm_ne_top).symm
  have hA : A.toReal = section5_centeredOsc (n - 1) hd v R₀ := by
    unfold section5_centeredOsc
    rw [dif_pos hR₀]
    try rfl
  have hA₀ : A₀.toReal = section5_pointedOsc (n - 1) hd v R₀ := by
    unfold section5_pointedOsc
    rw [dif_pos hR₀]
    try rfl
  have hAm : MemLp (fun t => v t - average μ₀ v) 2 μ₀ := hvL2.sub (memLp_const _)
  have hA₀m : MemLp (fun t => v t - v 0) 2 μ₀ := hvL2.sub (memLp_const _)
  have hAtop : A ≠ ⊤ := hAm.eLpNorm_ne_top
  have hA₀top : A₀ ≠ ⊤ := hA₀m.eLpNorm_ne_top
  have hnn := fun r (_ : 0 < r) (_ : r ≤ R₀) => section5_centeredOsc_nonneg (n - 1) hd v r
  have hnn₀ := fun r (_ : 0 < r) (_ : r ≤ R₀) => section5_pointedOsc_nonneg (n - 1) hd v r
  have hwtop : w ≠ ⊤ := by rw [hw]; exact ENNReal.ofReal_ne_top
  have hw₀top : w₀ ≠ ⊤ := by rw [hw₀]; exact ENNReal.ofReal_ne_top
  have hwr : w.toReal = section5_centeredOsc (n - 1) hd v R := by
    rw [hw, ENNReal.toReal_ofReal (section5_centeredOsc_nonneg _ _ _ _)]
  have hw₀r : w₀.toReal = section5_pointedOsc (n - 1) hd v R := by
    rw [hw₀, ENNReal.toReal_ofReal (section5_pointedOsc_nonneg _ _ _ _)]
  refine ⟨fun _ hgap => ?_, fun hpa => ?_, fun _ hgap₀ => ?_⟩
  · have h := hpow a (K * M.toReal) (section5_centeredOsc (n - 1) hd v) ha0 ha1 hKM hgap hnn
      hstep R hR hRR₀
    refine section5_ennreal_bound_of_real w M A hwtop hMtop hAtop C₁ _ K _ hC₁.le hK.le
      (Real.rpow_nonneg hR.le _) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · exact hwr.trans_le (h.trans_eq (congrArg
        (fun x => C₁ * (K * M.toReal + x) * R ^ min a p) hA.symm))
  · have hstep' : ∀ ρ R', 0 < ρ → ρ < R' → R' ≤ R₀ →
        section5_centeredOsc (n - 1) hd v ρ ≤
          (ρ / R') ^ a * section5_centeredOsc (n - 1) hd v R' + K * M.toReal * R' ^ a := by
      intro ρ R' hρ hρR' hR'
      have hpa' : 1 + σ - 2 * s = a := hpa
      exact (hstep ρ R' hρ hρR' hR').trans_eq (congrArg (fun x => (ρ / R') ^ a *
        section5_centeredOsc (n - 1) hd v R' + K * M.toReal * R' ^ x) hpa')
    have h := hres a (K * M.toReal) (section5_centeredOsc (n - 1) hd v) ha0 ha1 hKM hnn
      hstep' R hR hRR₀
    have hlog : 0 ≤ Real.log (R₀ / R) :=
      Real.log_nonneg ((one_le_div hR).2 hRR₀'.le)
    refine section5_ennreal_bound_of_real w M A hwtop hMtop hAtop C₂ _ K _ hC₂.le hK.le
      (mul_nonneg (Real.rpow_nonneg hR.le _) hlog) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hmin : min a p = a := by rw [hpa, min_self]
      exact hwr.trans_le (h.trans_eq (by
        rw [hmin, ← hA]
        ring))
  · have h := hsh a₀ (K * M.toReal) ε (section5_pointedOsc (n - 1) hd v) ha₀0 ha₀1 hKM hε hgap₀
      hnn₀ hstep₀ R hR hRR₀
    refine section5_ennreal_bound_of_real w₀ M A₀ hw₀top hMtop hA₀top C₃ _ K _ hC₃.le hK.le
      (Real.rpow_nonneg (by positivity) _) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · exact hw₀r.trans_le (h.trans_eq (congrArg
        (fun x => C₃ * (K * M.toReal + x) * (ε + R ^ 2) ^ (min a₀ p / 2)) hA₀.symm))

end PaperFormalization.Internal

end
