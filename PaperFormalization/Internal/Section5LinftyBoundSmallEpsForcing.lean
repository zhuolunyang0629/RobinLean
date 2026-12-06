module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsDensity
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # I01 Forcing -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- A finite source norm gives weighted Lp forcing with a constant chosen
before epsilon and s. The radial exponent records the effective dimension. -/
theorem section5_linfty_i01_exists_weighted_forcing_bound
    (d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : 2 < p)
    (hτ : 0 < (d : ℝ) + (τ - 1 + 2 / p) * p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ε s : ℝ) (hε : 0 < ε),
      ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
        (F : E d → V),
      LocallyIntegrableOn F (Metric.ball 0 1) volume →
      section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤ →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      MemLp (fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x) (ENNReal.ofReal p) ν ∧
      eLpNorm (fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x) (ENNReal.ofReal p) ν ≤
        C * section5WeightedNorm ε hε τ s (Metric.ball 0 1) F := by
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let ρ := τ - 1 + 2 / p
  let R : E d → ℝ := fun x => ‖x‖ ^ ρ
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hR : MemLp R (ENNReal.ofReal p) m :=
    section5_linfty_radial_data_memLp d hd ρ 1 p zero_le_one hp0 hτ ℝ R
      (measurable_norm.pow_const ρ).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) ρ), one_mul])
  let N := (eLpNorm R (ENNReal.ofReal p) m).toNNReal
  have hN : (N : ℝ≥0∞) = eLpNorm R (ENNReal.ofReal p) m :=
    ENNReal.coe_toNNReal hR.eLpNorm_ne_top
  refine ⟨2 * N + 1, by positivity, ?_⟩
  intro ε s hε hε1 hs hs1 V _ _ F hF hfinite ν
  let a : E d → ℝ := fun x => ε + ‖x‖ ^ 2
  let M := (section5WeightedNorm ε hε τ s (Metric.ball 0 1) F).toReal
  have ha : Measurable a := by fun_prop
  have hapos (x : E d) : 0 < a x := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hf : AEStronglyMeasurable (fun x => (a x)⁻¹ • F x) m :=
    ha.inv.aestronglyMeasurable.smul hF.aestronglyMeasurable
  have hroot : AEStronglyMeasurable (fun x => a x ^ (1 / p) • ((a x)⁻¹ • F x)) m :=
    (ha.pow_const _).aestronglyMeasurable.smul hf
  have hm := section5_linfty_restrict_puncture d hd (Metric.ball 0 1)
  have hfpunct : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1 \ {0})) := by
    rw [hm]
    exact hF.aestronglyMeasurable
  have hb := (section5_weighted_ae_bound d ε hε τ s M (Metric.ball 0 1) V F
    ENNReal.toReal_nonneg hfpunct).1 (by
      dsimp only [M]
      rw [ENNReal.ofReal_toReal hfinite.ne])
  have hrootbound : ∀ᵐ x ∂m,
      ‖a x ^ (1 / p) • ((a x)⁻¹ • F x)‖ ≤ (2 * M) * ‖R x‖ := by
    have hmem : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E d) 1 \ {0}),
        x ∈ Metric.ball (0 : E d) 1 \ {0} :=
      ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton (0 : E d)))
    rw [hm] at hb hmem
    filter_upwards [hb, hmem] with x hx hmem
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hmem.2
    have hx1 : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hmem.1).le
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hapos x).le _),
      Real.norm_of_nonneg (inv_nonneg.mpr (hapos x).le)]
    calc
      a x ^ (1 / p) * ((a x)⁻¹ * ‖F x‖) ≤
          a x ^ (1 / p) * ((a x)⁻¹ * (M * (‖x‖ ^ τ * a x ^ (1 - s)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
          (inv_nonneg.mpr (hapos x).le)) (Real.rpow_nonneg (hapos x).le _)
      _ = M * ‖x‖ ^ τ * a x ^ (1 / p - s) := by
        rw [← Real.rpow_neg_one (a x)]
        have hpow : a x ^ (1 / p) * (a x ^ (-1 : ℝ) * a x ^ (1 - s)) =
            a x ^ (1 / p - s) := by
          rw [← Real.rpow_add (hapos x), ← Real.rpow_add (hapos x)]
          congr 1
          ring
        calc
          _ = (M * ‖x‖ ^ τ) *
              (a x ^ (1 / p) * (a x ^ (-1 : ℝ) * a x ^ (1 - s))) := by ring
          _ = _ := by rw [hpow]
      _ ≤ M * ‖x‖ ^ τ * (2 * ‖x‖ ^ (2 / p - 1)) :=
        mul_le_mul_of_nonneg_left
          (section5_linfty_i01_root_weight_bound ε ‖x‖ s p hε hε1 hxpos hx1 hs hs1 hp)
          (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg x) τ))
      _ = (2 * M) * ‖R x‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) ρ)]
        dsimp only [R, ρ]
        rw [show τ - 1 + 2 / p = τ + (2 / p - 1) by ring, Real.rpow_add hxpos]
        ring
  have hbound : eLpNorm (fun x => (a x)⁻¹ • F x) (ENNReal.ofReal p) ν ≤
      (2 * N + 1 : ℝ≥0) * section5WeightedNorm ε hε τ s (Metric.ball 0 1) F := by
    rw [section5_linfty_i01_eLpNorm_withDensity m a ha hapos p hp0 _ hf]
    calc
      _ ≤ ENNReal.ofReal (2 * M) * eLpNorm R (ENNReal.ofReal p) m :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hroot hrootbound _
      _ = (2 * (N : ℝ≥0∞)) * section5WeightedNorm ε hε τ s (Metric.ball 0 1) F := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_toReal hfinite.ne, ← hN]
        ring
      _ ≤ _ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one]
        exact mul_le_mul' (le_add_of_nonneg_right zero_le_one) le_rfl
  exact ⟨lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite), hbound⟩

/-- Both I01 source terms have uniform integrability above the effective
dimension, with all exponents and constants selected before epsilon and s. -/
theorem section5_linfty_i01_exists_uniform_data
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p : ℝ, (d : ℝ) + 2 < p ∧ ∃ CF CG : ℝ≥0, 0 < CF ∧ 0 < CG ∧
      ∀ (ε s : ℝ) (hε : 0 < ε), ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (F : E d → E d) (G : E d → ℝ),
      LocallyIntegrableOn F (Metric.ball 0 1) volume →
      LocallyIntegrableOn G (Metric.ball 0 1) volume →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      MemLp (fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x) (ENNReal.ofReal p) ν ∧
      MemLp (fun x => (ε + ‖x‖ ^ 2)⁻¹ * G x) (ENNReal.ofReal (p / 2)) ν ∧
      eLpNorm (fun x => (ε + ‖x‖ ^ 2)⁻¹ • F x) (ENNReal.ofReal p) ν ≤
        CF * section5WeightedNorm ε hε σ s (Metric.ball 0 1) F ∧
      eLpNorm (fun x => (ε + ‖x‖ ^ 2)⁻¹ * G x) (ENNReal.ofReal (p / 2)) ν ≤
        CG * section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (section5_linfty_i01_exists_data_exponent d hd σ hσ).elim fun p hp => by
    have hp2 : 2 < p := by linarith only [hdR, hp.1]
    have hp4 : 2 < p / 2 := by linarith only [hdR, hp.1]
    exact (section5_linfty_i01_exists_weighted_forcing_bound d (by omega) σ p hp2 hp.2.1).elim
      fun CF hCF =>
      (section5_linfty_i01_exists_weighted_forcing_bound d (by omega) (σ - 1) (p / 2)
        hp4 hp.2.2).elim fun CG hCG => by
        refine ⟨p, hp.1, CF, CG, hCF.1, hCG.1, ?_⟩
        intro ε s hε hε1 hs hs1 F G hF hG hFn hGn ν
        have hf := hCF.2 ε s hε hε1 hs hs1 (E d) F hF hFn
        have hg := hCG.2 ε s hε hε1 hs hs1 ℝ G hG hGn
        simpa only [smul_eq_mul] using ⟨hf.1, hg.1, hf.2, hg.2⟩

end PaperFormalization.Internal

end
