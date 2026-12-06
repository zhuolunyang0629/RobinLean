module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneH10
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneZeroEnergy
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneVectorExponent
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsWeightedSobolev
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsForcing
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsWeightedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # One-dimensional I01: OneZeroTruncationNorm -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The d = 1 truncation norm bound when the scalar forcing is zero: only the vector forcing
enters, through the weighted `L^p` forcing estimate and the weighted `q = 6` embedding. -/
theorem section5_linfty_i01_exists_zero_truncation_norm_bound_one
    (d : ℕ) (hd : d = 1) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p C : ℝ, (d : ℝ) + 2 < p ∧ 0 < C ∧
      ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ), ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F (fun _ => 0) →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      ∀ k : ℝ, 0 ≤ k →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      let q : ℝ := 2 + 4 / (d : ℝ)
      let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal
      MemLp (fun x => max (u.val.fst x - k) 0) (ENNReal.ofReal q) ν ∧
      (eLpNorm (fun x => max (u.val.fst x - k) 0) (ENNReal.ofReal q) ν).toReal ≤
        C * M * (ν.real {x | k < u.val.fst x}) ^ (1 / 2 - 1 / p) := by
  classical
  subst hd
  let m := volume.restrict (Metric.ball (0 : E 1) 1)
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have hq6 : (2 + 4 / ((1 : ℕ) : ℝ) : ℝ) = 6 := by rw [hcast]; norm_num
  have hq0 : (0 : ℝ) < 2 + 4 / ((1 : ℕ) : ℝ) := by rw [hq6]; norm_num
  exact (section5_linfty_i01_exists_vector_data_exponent 1 le_rfl σ hσ).elim fun p hp => by
    have hpD : ((1 : ℕ) : ℝ) + 2 < p := hp.1
    have hp0 : 0 < p := by linarith only [hpD, hcast]
    have hp2 : 2 < p := by linarith only [hpD, hcast]
    exact (section5_linfty_i01_exists_weighted_forcing_bound 1 le_rfl σ p hp2 hp.2).elim
      fun CF hCF => by
      have hx := section5_linfty_i01_iteration_exponents 1 le_rfl p hpD
      let α : ℝ := 1 / 2 - 1 / p
      have hα : 0 < α := lt_trans (div_pos zero_lt_one hq0) hx.2.1
      exact (section5_linfty_i01_one_h10_weighted_sobolev).elim fun S hS => by
        refine ⟨p, (S : ℝ) * (CF : ℝ) + 1, hpD, by positivity, ?_⟩
        intro ε γ s hε hγ hε1 hs hs1 u F hu0 hu hF k hk ν q M
        have hνle := section5_linfty_i01_measure_le 1 ε hε.le hε1
        have : IsFiniteMeasure ((2 : ℝ≥0∞) • m) := by
          change IsFiniteMeasure ((2 : ℝ≥0) • m)
          infer_instance
        have : IsFiniteMeasure ν := isFiniteMeasure_of_le ((2 : ℝ≥0∞) • m) hνle
        have hdata := hCF.2 ε s hε hε1 hs hs1 (E 1) F hu.1 hF
        let F₀ : E 1 → E 1 := fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x
        let NF := (eLpNorm F₀ (ENNReal.ofReal p) ν).toReal
        have hNF : NF ≤ (CF : ℝ) * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.ne) hdata.2
          simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h
        let A := {x : E 1 | k < u.val.fst x}
        let a := ν.real A
        have ha : 0 ≤ a := ENNReal.toReal_nonneg
        have hA : MeasurableSet A := measurableSet_lt measurable_const
          (Lp.stronglyMeasurable u.val.fst).measurable
        exact (section5_linfty_i01_zero_truncation_weighted_energy 1 le_rfl ε γ σ s
          hε hε1 hγ hσ hs hs1 u F hu0 hu hF k hk).elim fun v hv => by
          have hgrad : MemLp (v.val.snd : E 1 → E 1) 2 ν := hv.2.2.2.1
          have hq : ENNReal.ofReal q = 6 := by
            rw [show q = 6 from hq6]
            norm_num
          have hSob : eLpNorm v.val.fst (ENNReal.ofReal q) ν ≤ S * eLpNorm v.val.snd 2 ν := by
            have h := hS.2 ε hε.le v hv.1
            rw [hq]
            exact h
          have hvq : MemLp (v.val.fst : E 1 → ℝ) (ENNReal.ofReal q) ν :=
            lt_of_le_of_lt hSob (ENNReal.mul_lt_top ENNReal.coe_lt_top hgrad)
          let X := (eLpNorm v.val.snd 2 ν).toReal
          let W := (eLpNorm v.val.fst (ENNReal.ofReal q) ν).toReal
          have hWX : W ≤ (S : ℝ) * X := by
            have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hgrad.ne) hSob
            simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hh
          have hrep := (section5_linfty_i01_ae_iff 1 ε hε _).mpr hv.2.1
          have hgRep := (section5_linfty_i01_ae_iff 1 ε hε _).mpr hv.2.2.1
          have hgsupp : ∀ᵐ x ∂ν, x ∉ A → ‖v.val.snd x‖ = 0 := by
            filter_upwards [hgRep] with x hx hmem
            rw [hx, ite_eq_right (show ¬ k < u.val.fst x from hmem), norm_zero]
          let rF : ℝ := 1 / (1 / p + 1 / 2)
          have hrF : 0 < rF := by dsimp only [rF]; positivity
          have htrF : Real.HolderTriple p 2 rF :=
            ⟨by dsimp only [rF]; field_simp, hp0, by norm_num⟩
          have : ENNReal.HolderTriple (ENNReal.ofReal p) 2 (ENNReal.ofReal rF) := by
            simpa only [ENNReal.ofReal_ofNat] using htrF.ennrealOfReal
          have hrF1 : 1 ≤ ENNReal.ofReal rF := by
            have hh : 1 ≤ rF := (le_div_iff₀ (by positivity : 0 < 1 / p + 1 / 2)).mpr (by
              dsimp only [α] at hα
              linarith only [hα])
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
          have hθF : 1 - 1 / (ENNReal.ofReal rF).toReal = α := by
            rw [ENNReal.toReal_ofReal hrF.le]
            dsimp only [rF, α]
            field_simp
            ring
          have hflux : (∫ x, inner ℝ (F₀ x) (v.val.snd x) ∂ν) ≤ NF * X * a ^ α := by
            have hp2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
              simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le
            have hf2 := hdata.1.mono_exponent hp2'
            have hfluxI : Integrable (fun x => inner ℝ (F₀ x) (v.val.snd x)) ν :=
              (L2.integrable_inner (𝕜 := ℝ) (hf2.toLp F₀) (hgrad.toLp v.val.snd)).congr (by
                filter_upwards [hf2.coeFn_toLp, hgrad.coeFn_toLp] with x hx hy
                rw [hx, hy])
            have hnormI := hf2.norm.integrable_mul hgrad.norm
            have hh := section5_linfty_i01_level_set_holder ν A hA (measure_lt_top ν A)
              (ENNReal.ofReal p) 2 (ENNReal.ofReal rF) hrF1 (by rw [hθF]; exact hα.le)
              (fun x => ‖F₀ x‖) (fun x => ‖v.val.snd x‖) hdata.1.norm hgrad.norm hgsupp
            rw [eLpNorm_norm F₀ hdata.1.aestronglyMeasurable,
              eLpNorm_norm v.val.snd hgrad.aestronglyMeasurable, hθF] at hh
            exact (integral_mono_ae hfluxI hnormI
              (.of_forall fun x => real_inner_le_norm _ _)).trans ((le_abs_self _).trans hh)
          have henergy : X ^ 2 ≤ (NF * a ^ α) * X :=
            hv.2.2.2.2.trans (hflux.trans_eq (by ring))
          have hX : X ≤ NF * a ^ α := by
            by_cases hx0 : X = 0
            · rw [hx0]; positivity
            · have hxpos : 0 < X := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
              exact le_of_mul_le_mul_right (by simpa only [pow_two] using henergy) hxpos
          have hM : 0 ≤ M := ENNReal.toReal_nonneg
          have haα : 0 ≤ a ^ α := Real.rpow_nonneg ha _
          have h1 : (S : ℝ) * NF ≤ (S : ℝ) * (CF : ℝ) * M := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hNF S.coe_nonneg
          have h2 : (S : ℝ) * (CF : ℝ) * M ≤ ((S : ℝ) * (CF : ℝ) + 1) * M := by
            nlinarith only [hM]
          have hfinal : W ≤ ((S : ℝ) * (CF : ℝ) + 1) * M * a ^ α :=
            calc
              W ≤ (S : ℝ) * X := hWX
              _ ≤ (S : ℝ) * (NF * a ^ α) := mul_le_mul_of_nonneg_left hX S.coe_nonneg
              _ = (S : ℝ) * NF * a ^ α := by ring
              _ ≤ ((S : ℝ) * (CF : ℝ) + 1) * M * a ^ α :=
                mul_le_mul_of_nonneg_right (h1.trans h2) haα
          refine ⟨(memLp_congr_ae hrep).mp hvq, ?_⟩
          rw [← eLpNorm_congr_ae hrep]
          exact hfinal

end PaperFormalization.Internal

end
