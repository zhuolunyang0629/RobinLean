module

public import PaperFormalization.Internal.Section5LinftyBoundLineEnergyEstimate
public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsUniformData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Lemma 5.3 for `ε ≥ 1`: the uniform weighted-data bound on the line -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The large-ε bound on the line, with one constant chosen before
ε and γ (in fact before s as well). -/
theorem section5_linfty_i02_line_exists_weighted_norm_bound
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      1 ≤ ε → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E 1) 1, Metric.isOpen_ball⟩ : O 1)))
        (F : E 1 → E 1) (G : E 1 → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
          section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E 1) 1)
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let c := ((m Set.univ) ^ (1 / 2 : ℝ)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hcf : (m Set.univ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top m _)
  exact (section5_linfty_i02_exists_scalar_norm_constant 1 (by norm_num) σ hσ).elim fun CG hCG => by
    let C := (c + 1) ^ 2 * (2 + CG)
    have hC : 0 < C := mul_pos (sq_pos_of_pos (by positivity)) (by linarith only [hCG.1])
    have hcc : c ^ 2 ≤ (c + 1) ^ 2 := by nlinarith only [hc]
    have hCF : c ^ 2 * 2 ≤ C := by
      exact (mul_le_mul_of_nonneg_right hcc (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hCG.1]) (sq_nonneg _))
    have hCG' : c ^ 2 * CG ≤ C := by
      exact (mul_le_mul_of_nonneg_right hcc hCG.1.le).trans
        (mul_le_mul_of_nonneg_left (by linarith only []) (sq_nonneg _))
    refine ⟨C, hC, ?_⟩
    intro ε γ s hε hγ hε1 hs u F G hu0 hu hF hG
    let MF := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal
    let MG := (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
    let NF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
    let NG := (eLpNorm (fun x => ε⁻¹ * G x) 1 m).toReal
    have hMF : 0 ≤ MF := ENNReal.toReal_nonneg
    have hMG : 0 ≤ MG := ENNReal.toReal_nonneg
    have hFn := section5_linfty_i02_forcing_memLp_top 1 (by norm_num) ε σ s
      hε hε1 hσ hs F hu.1 hF
    have hGn : MemLp (fun x => ε⁻¹ * G x) 1 m := by
      simpa only [Nat.cast_one] using section5_linfty_i02_scalar_memLp_dimension 1
        (by norm_num) ε σ s hε hε1 hσ hs G hu.2.1 hG
    have hNF : NF ≤ 2 * MF := by
      have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFn.2
      rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hMF)] at hi
      exact hi
    have hNG : NG ≤ CG * MG := by
      simpa only [Nat.cast_one] using hCG.2 ε s hε hε1 hs G hu.2.1 hG
    have hF2 : (eLpNorm (fun x => ε⁻¹ • F x) 2 m).toReal ≤ NF * c := by
      have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (2 : ℝ≥0∞)) (q := ∞) le_top hFn.1.aestronglyMeasurable
      norm_num only [ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero] at hb
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hFn.1.eLpNorm_ne_top hcf) hb
      simpa only [ENNReal.toReal_mul] using hr
    have hb := section5_linfty_line_normalized_norm_bound 1 ε γ hε hγ u F G
      (hFn.1.mono_exponent le_top) hGn hu0 hu
    have hT : c * ((eLpNorm (fun x => ε⁻¹ • F x) 2 m).toReal + c * NG) ≤ C * (MF + MG) := by
      calc
        _ ≤ c * ((2 * MF) * c + c * (CG * MG)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (hF2.trans (mul_le_mul_of_nonneg_right hNF hc))
            (mul_le_mul_of_nonneg_left hNG hc)) hc
        _ ≤ C * (MF + MG) := by
          have hf := mul_le_mul_of_nonneg_right hCF hMF
          have hg := mul_le_mul_of_nonneg_right hCG' hMG
          nlinarith only [hf, hg]
    calc
      eLpNorm u.val.fst ∞ m ≤ ENNReal.ofReal
        (c * ((eLpNorm (fun x => ε⁻¹ • F x) 2 m).toReal + c * NG)) := hb
      _ ≤ ENNReal.ofReal (C * (MF + MG)) := ENNReal.ofReal_le_ofReal hT
      _ = _ := by
        dsimp only [MF, MG]
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hMF hMG,
          ENNReal.ofReal_toReal hF.ne, ENNReal.ofReal_toReal hG.ne]

end PaperFormalization.Internal

end
