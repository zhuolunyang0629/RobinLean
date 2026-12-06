module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Internal.Section5SphereMass

/-! # Variance and odd-mean identities for Section 5 sphere measures -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

/-- S05: real L² Pythagoras about the probability mean on a frozen sphere. -/
theorem section5_sphere_variance (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    let ν := PaperFormalization.Section5.section5SphereProbability d hd R hR
    MemLp v 2 ν →
      (∫ t, |v t - c| ^ 2 ∂ν) =
        (∫ t, |v t - average ν v| ^ 2 ∂ν) + |average ν v - c| ^ 2 := by
  dsimp only
  intro hv
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    PaperFormalization.Section5.section5SphereProbability d hd R hR
  have hmass := (section5_sphere_mass d hd R hR).2.2
  let : IsProbabilityMeasure ν := ⟨hmass⟩
  let m : ℝ := average ν v
  have hvin : Integrable v ν := hv.integrable (by norm_num)
  have hcenter_mean : ∫ t, (v t - m) ∂ν = 0 := by
    rw [integral_sub hvin (integrable_const m), integral_const,
      measureReal_def, hmass, ENNReal.toReal_one, one_smul]
    simp [m, average_eq_integral]
  have hcenter_sq : Integrable (fun t => (v t - m) ^ 2) ν := by
    exact (hv.sub (memLp_const m)).integrable_sq
  have hcross : Integrable (fun t => (2 * (m - c)) * (v t - m)) ν :=
    (hvin.sub (integrable_const m)).const_mul _
  have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (m - c) ^ 2) ν :=
    integrable_const _
  have hexpand (t : EuclideanSpace ℝ (Fin d)) :
      |v t - c| ^ 2 = (v t - m) ^ 2 +
        ((2 * (m - c)) * (v t - m) + (m - c) ^ 2) := by
    rw [sq_abs]
    dsimp [m]
    ring
  have hsplit1 :
      (∫ t, (v t - m) ^ 2 +
        ((2 * (m - c)) * (v t - m) + (m - c) ^ 2) ∂ν) =
        (∫ t, (v t - m) ^ 2 ∂ν) +
          ∫ t, (2 * (m - c)) * (v t - m) + (m - c) ^ 2 ∂ν := by
    simpa only [Pi.add_apply] using integral_add hcenter_sq (hcross.add hconst)
  have hsplit2 :
      (∫ t, (2 * (m - c)) * (v t - m) + (m - c) ^ 2 ∂ν) =
        (∫ t, (2 * (m - c)) * (v t - m) ∂ν) +
          ∫ t, (m - c) ^ 2 ∂ν := by
    simpa only [Pi.add_apply] using integral_add hcross hconst
  calc
    (∫ t, |v t - c| ^ 2 ∂ν) =
        ∫ t, ((v t - m) ^ 2 +
          ((2 * (m - c)) * (v t - m) + (m - c) ^ 2)) ∂ν := by
            exact integral_congr_ae (Eventually.of_forall (fun t => hexpand t))
    _ = (∫ t, (v t - m) ^ 2 ∂ν) +
          ((∫ t, (2 * (m - c)) * (v t - m) ∂ν) +
            ∫ t, (m - c) ^ 2 ∂ν) := by
            exact hsplit1.trans
              (congrArg (fun z => (∫ t, (v t - m) ^ 2 ∂ν) + z) hsplit2)
    _ = (∫ t, (v t - m) ^ 2 ∂ν) + (0 + (m - c) ^ 2) := by
            rw [integral_const_mul, hcenter_mean, integral_const]
            simp [measureReal_def]
    _ = (∫ t, |v t - average ν v| ^ 2 ∂ν) + |average ν v - c| ^ 2 := by
            dsimp [m]
            simp [sq_abs]

/-- An invariant finite-measure oddness helper for S06. -/
theorem section5_odd_mean_of_map_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (Q : α → α) (hQ : Measurable Q)
    (v : α → ℝ) (hv : Integrable v ν)
    (hmap : Measure.map Q ν = ν)
    (hodd : ∀ᵐ t ∂ν, v (Q t) = -v t) : average ν v = 0 := by
  have hmap_integral : ∫ t, v t ∂ν = ∫ t, v (Q t) ∂ν := by
    calc
      ∫ t, v t ∂ν = ∫ t, v t ∂Measure.map Q ν := by rw [hmap]
      _ = ∫ t, v (Q t) ∂ν :=
        integral_map hQ.aemeasurable (hmap.symm ▸ hv.aestronglyMeasurable)
  have hmap_average : average ν v = average ν (fun t => v (Q t)) := by
    rw [average_eq, average_eq, hmap_integral]
  have hself : average ν v = -average ν v := calc
    average ν v = average ν (fun t => v (Q t)) := hmap_average
    _ = average ν (fun t => -v t) := average_congr hodd
    _ = -average ν v := average_neg ν v
  linarith

end PaperFormalization.Internal

end
