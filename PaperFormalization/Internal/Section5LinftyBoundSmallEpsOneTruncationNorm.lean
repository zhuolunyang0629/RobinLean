module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneZeroTruncationNorm
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneAbsorb
public import PaperFormalization.Internal.Section5WeightedAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One-dimensional I01: OneTruncationNorm -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The d = 1 truncation norm bound for general source data: the scalar forcing is absorbed
into the divergence forcing through its primitive `H(x) = ∫₀ˣ G`, with weighted norm at most
`σ⁻¹` times the scalar weighted norm; no `L²` or `L^{p/2}` assumption on `G` is used. -/
theorem section5_linfty_i01_exists_truncation_norm_bound_one
    (d : ℕ) (hd : d = 1) (σ : ℝ) (hσ : 0 < σ) :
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
  subst hd
  exact (section5_linfty_i01_exists_zero_truncation_norm_bound_one 1 rfl σ hσ).elim fun p hp =>
    hp.elim fun C hC => by
      have hc : 0 ≤ 1 / σ := by positivity
      refine ⟨p, C * (1 + 1 / σ), hC.1, mul_pos hC.2.1 (by positivity), ?_⟩
      intro ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG k hk ν q M
      exact (section5_linfty_i01_one_exists_primitive ε σ s hε hε1 hσ hs hs1 G hu.2.1 hG).elim
        fun H hH => by
        have hNH : section5WeightedNorm ε hε σ s (Metric.ball 0 1) H ≤
            ENNReal.ofReal (1 / σ) * section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G :=
          hH.2.1
        have hpunct := section5_linfty_restrict_puncture 1 le_rfl (Metric.ball (0 : E 1) 1)
        have hFp : AEStronglyMeasurable F (volume.restrict (Metric.ball (0 : E 1) 1 \ {0})) := by
          rw [hpunct]
          exact hu.1.aestronglyMeasurable
        have hNT : section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => F x + H x) ≤
            section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
              ENNReal.ofReal (1 / σ) * section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G :=
          (section5_weighted_add 1 ε hε σ s (Metric.ball 0 1) (E 1) F H
            hFp hH.1.aestronglyMeasurable).trans (add_le_add le_rfl hNH)
        have hGc : ENNReal.ofReal (1 / σ) *
            section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne
        have hNTfin : section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => F x + H x) < ⊤ :=
          lt_of_le_of_lt hNT (ENNReal.add_lt_top.mpr ⟨hF, lt_top_iff_ne_top.mpr hGc⟩)
        have hsol := section5_linfty_i01_one_absorb_primitive ε γ hε hγ u F G hu H hH.1 hH.2.2
        have hn := hC.2.2 ε γ s hε hγ hε1 hs hs1 u (fun x => F x + H x) hu0 hsol hNTfin k hk
        have hNTreal :
            (section5WeightedNorm ε hε σ s (Metric.ball 0 1) (fun x => F x + H x)).toReal ≤
              (1 + 1 / σ) * M := by
          have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.ne, hGc⟩) hNT
          rw [ENNReal.toReal_add hF.ne hGc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hh
          have hcross : 0 ≤ 1 / σ * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal :=
            mul_nonneg hc ENNReal.toReal_nonneg
          have hg0 : 0 ≤ (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal :=
            ENNReal.toReal_nonneg
          have hMdef : M = (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
              (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal := rfl
          rw [hMdef]
          nlinarith only [hh, hcross, hg0]
        refine ⟨hn.1, hn.2.trans ?_⟩
        rw [mul_assoc C (1 + 1 / σ) M]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNTreal hC.2.1.le)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)

end PaperFormalization.Internal

end
