module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPlaneH10
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsWeightedSobolev
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsForcing
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsWeightedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # I01 TwoLeTruncationNorm -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

theorem section5_linfty_i01_exists_truncation_norm_bound_two_le
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p C : ℝ, (d : ℝ) + 2 < p ∧ 0 < C ∧
      ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ), ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ k : ℝ, 0 ≤ k →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      let q : ℝ := 2 + 4 / (d : ℝ)
      let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
        (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
      MemLp (fun x => max (u.val.fst x - k) 0) (ENNReal.ofReal q) ν ∧
      (eLpNorm (fun x => max (u.val.fst x - k) 0) (ENNReal.ofReal q) ν).toReal ≤
        C * M * (ν.real {x | k < u.val.fst x}) ^ (1 / 2 - 1 / p) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let q : ℝ := 2 + 4 / (d : ℝ)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let V : ℝ := 2 * m.real Set.univ + 1
  have hV : 0 < V := by dsimp only [V]; positivity
  exact (section5_linfty_i01_exists_uniform_data d (by omega) σ hσ).elim fun p hp =>
    hp.2.elim fun CF hCF => hCF.elim fun CG hCG => by
      have hpD : (d : ℝ) + 2 < p := hp.1
      have hp0 : 0 < p := (by positivity : 0 < (d : ℝ) + 2).trans hpD
      have hx := section5_linfty_i01_iteration_exponents d (by omega) p hpD
      let α : ℝ := 1 / 2 - 1 / p
      let β : ℝ := 1 - 2 / p - 1 / q
      have hα : 0 < α := lt_trans (div_pos zero_lt_one hq0) hx.2.1
      have hη : 0 < β - α := hx.2.2.1
      have hβ : 0 < β := by linarith only [hα, hη]
      exact (section5_linfty_i01_h10_weighted_sobolev_two_le d hd).elim fun S hS => by
        let B : ℝ := (S : ℝ) * ((CF : ℝ) + (S : ℝ) * (CG : ℝ) * V ^ (β - α))
        have hB : 0 ≤ B := by dsimp only [B]; positivity
        refine ⟨p, B + 1, hpD, by positivity, ?_⟩
        intro ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG k hk ν q' M
        have hνle := section5_linfty_i01_measure_le d ε hε.le hε1
        have : IsFiniteMeasure ((2 : ℝ≥0∞) • m) := by
          change IsFiniteMeasure ((2 : ℝ≥0) • m)
          infer_instance
        have : IsFiniteMeasure ν := isFiniteMeasure_of_le ((2 : ℝ≥0∞) • m) hνle
        have hdata := hCG.2.2 ε s hε hε1 hs hs1 F G hu.1 hu.2.1 hF hG
        let F₀ : E d → E d := fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x
        let G₀ : E d → ℝ := fun x => (ε + ‖x‖ ^ 2)⁻¹ * G x
        let NF := (eLpNorm F₀ (ENNReal.ofReal p) ν).toReal
        let NG := (eLpNorm G₀ (ENNReal.ofReal (p / 2)) ν).toReal
        have hNF : NF ≤ (CF : ℝ) * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.ne) hdata.2.2.1
          simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h
        have hNG : NG ≤ (CG : ℝ) * (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hG.ne) hdata.2.2.2
          simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h
        let A := {x : E d | k < u.val.fst x}
        let a := ν.real A
        have ha : 0 ≤ a := ENNReal.toReal_nonneg
        have hA : MeasurableSet A := measurableSet_lt measurable_const
          (Lp.stronglyMeasurable u.val.fst).measurable
        have hAV : a ≤ V := by
          have hle : ν A ≤ (2 : ℝ≥0∞) * m Set.univ := by
            calc
              ν A ≤ ((2 : ℝ≥0∞) • m) A := hνle A
              _ = (2 : ℝ≥0∞) * m A := by simp only [Measure.smul_apply, smul_eq_mul]
              _ ≤ (2 : ℝ≥0∞) * m Set.univ :=
                mul_le_mul' le_rfl (measure_mono (Set.subset_univ A))
          have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_lt_top m _).ne) hle
          simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
          exact hh.trans (le_add_of_nonneg_right zero_le_one)
        exact (section5_linfty_i01_truncation_weighted_energy d (by omega) ε γ σ s
          hε hε1 hγ hσ hs hs1 u F G hu0 hu hF hG k hk).elim fun v hv => by
          have hgrad : MemLp (v.val.snd : E d → E d) 2 ν := hv.2.2.2.1
          have hSob := hS.2 ε hε.le v hv.1
          have hvq : MemLp (v.val.fst : E d → ℝ) (ENNReal.ofReal q) ν :=
            lt_of_le_of_lt hSob (ENNReal.mul_lt_top ENNReal.coe_lt_top hgrad)
          let X := (eLpNorm v.val.snd 2 ν).toReal
          let W := (eLpNorm v.val.fst (ENNReal.ofReal q) ν).toReal
          have hWX : W ≤ (S : ℝ) * X := by
            have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hgrad.ne) hSob
            simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hh
          have hrep := (section5_linfty_i01_ae_iff d ε hε _).mpr hv.2.1
          have hgRep := (section5_linfty_i01_ae_iff d ε hε _).mpr hv.2.2.1
          have hsupp : ∀ᵐ x ∂ν, x ∉ A → v.val.fst x = 0 := by
            filter_upwards [hrep] with x hx hmem
            rw [hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hmem))]
          have hgsupp : ∀ᵐ x ∂ν, x ∉ A → ‖v.val.snd x‖ = 0 := by
            filter_upwards [hgRep] with x hx hmem
            rw [hx, ite_eq_right (show ¬ k < u.val.fst x from hmem), norm_zero]
          let rF : ℝ := 1 / (1 / p + 1 / 2)
          let rG : ℝ := 1 / (2 / p + 1 / q)
          have hrF : 0 < rF := by dsimp only [rF]; positivity
          have hrG : 0 < rG := by dsimp only [rG]; positivity
          have htrF : Real.HolderTriple p 2 rF := ⟨by dsimp only [rF]; field_simp, hp0, by norm_num⟩
          have htrG : Real.HolderTriple (p / 2) q rG := ⟨by dsimp only [rG]; field_simp, by positivity, hq0⟩
          have : ENNReal.HolderTriple (ENNReal.ofReal p) 2 (ENNReal.ofReal rF) := by
            simpa only [ENNReal.ofReal_ofNat] using htrF.ennrealOfReal
          have : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (ENNReal.ofReal q) (ENNReal.ofReal rG) :=
            htrG.ennrealOfReal
          have hrF1 : 1 ≤ ENNReal.ofReal rF := by
            have hh : 1 ≤ rF := (le_div_iff₀ (by positivity : 0 < 1 / p + 1 / 2)).mpr (by
              dsimp only [α] at hα
              linarith only [hα])
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
          have hrG1 : 1 ≤ ENNReal.ofReal rG := by
            have hh : 1 ≤ rG := (le_div_iff₀ (by positivity : 0 < 2 / p + 1 / q)).mpr (by
              dsimp only [β] at hβ
              linarith only [hβ])
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
          have hθF : 1 - 1 / (ENNReal.ofReal rF).toReal = α := by
            rw [ENNReal.toReal_ofReal hrF.le]
            dsimp only [rF, α]
            field_simp
            ring
          have hθG : 1 - 1 / (ENNReal.ofReal rG).toReal = β := by
            rw [ENNReal.toReal_ofReal hrG.le]
            dsimp only [rG, β]
            field_simp
            ring
          have hflux : (∫ x, inner ℝ (F₀ x) (v.val.snd x) ∂ν) ≤ NF * X * a ^ α := by
            have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
              have hh : (2 : ℝ) ≤ p := by linarith only [hpD, hd0]
              simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
            have hf2 := hdata.1.mono_exponent hp2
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
            exact (integral_mono_ae hfluxI hnormI (.of_forall fun x => real_inner_le_norm _ _)).trans
              ((le_abs_self _).trans hh)
          have hscalar : |∫ x, G₀ x * v.val.fst x ∂ν| ≤ NG * W * a ^ β := by
            have hh := section5_linfty_i01_level_set_holder ν A hA (measure_lt_top ν A)
              (ENNReal.ofReal (p / 2)) (ENNReal.ofReal q) (ENNReal.ofReal rG) hrG1
              (by rw [hθG]; exact hβ.le) G₀ v.val.fst hdata.2.1 hvq hsupp
            simpa only [hθG] using hh
          have henergy : X ^ 2 ≤ (NF * a ^ α + (S : ℝ) * NG * a ^ β) * X := by
            have hneg := (neg_le_abs (∫ x, G₀ x * v.val.fst x ∂ν)).trans hscalar
            have hsc : NG * W * a ^ β ≤ NG * ((S : ℝ) * X) * a ^ β :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hWX ENNReal.toReal_nonneg) (Real.rpow_nonneg ha _)
            nlinarith only [hv.2.2.2.2, hflux, hneg, hsc]
          have hX : X ≤ NF * a ^ α + (S : ℝ) * NG * a ^ β := by
            by_cases hx0 : X = 0
            · rw [hx0]; positivity
            · have hxpos : 0 < X := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
              exact le_of_mul_le_mul_right (by simpa only [pow_two] using henergy) hxpos
          have hpower : a ^ β ≤ V ^ (β - α) * a ^ α := by
            by_cases ha0 : a = 0
            · simp only [ha0, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne', mul_zero, le_refl]
            · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              calc
                a ^ β = a ^ (β - α) * a ^ α := by rw [← Real.rpow_add hap]; congr 1; ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hAV hη.le)
                  (Real.rpow_nonneg ha _)
          have hW : W ≤ (S : ℝ) * (NF + (S : ℝ) * NG * V ^ (β - α)) * a ^ α := by
            calc
              W ≤ (S : ℝ) * (NF * a ^ α + (S : ℝ) * NG * a ^ β) :=
                hWX.trans (mul_le_mul_of_nonneg_left hX S.coe_nonneg)
              _ ≤ (S : ℝ) * (NF * a ^ α + (S : ℝ) * NG * (V ^ (β - α) * a ^ α)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left hpower
                    (mul_nonneg S.coe_nonneg (show 0 ≤ NG from ENNReal.toReal_nonneg))))
                  S.coe_nonneg
              _ = _ := by ring
          have hcoef : (S : ℝ) * (NF + (S : ℝ) * NG * V ^ (β - α)) ≤ B * M := by
            let c := (S : ℝ) * (CG : ℝ) * V ^ (β - α)
            have hc : 0 ≤ c := by dsimp only [c]; positivity
            have hGmult := mul_le_mul_of_nonneg_left hNG
              (mul_nonneg S.coe_nonneg (Real.rpow_nonneg hV.le (β - α)))
            have hsum : NF + (S : ℝ) * NG * V ^ (β - α) ≤
                ((CF : ℝ) + c) * M := by
              dsimp only [c, M]
              nlinarith only [hNF, hGmult,
                mul_nonneg CF.coe_nonneg (ENNReal.toReal_nonneg
                  (a := section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G)),
                mul_nonneg hc (ENNReal.toReal_nonneg
                  (a := section5WeightedNorm ε hε σ s (Metric.ball 0 1) F))]
            simpa only [B, c, mul_assoc] using mul_le_mul_of_nonneg_left hsum S.coe_nonneg
          have hfinal : W ≤ (B + 1) * M * a ^ α :=
            hW.trans ((mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ha _)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                  (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) (Real.rpow_nonneg ha _)))
          refine ⟨(memLp_congr_ae hrep).mp hvq, ?_⟩
          rw [← eLpNorm_congr_ae hrep]
          exact hfinal



end PaperFormalization.Internal

end
