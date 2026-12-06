module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos
import PaperFormalization.Internal.Section2SepHolderAux

/-! # Separated Hölder helpers: transferring patch bounds to a glued continuous representative

If two continuous functions agree a.e. with the same function on an open patch, they agree on the patch
(full support of volume), so the sup and `β`-Hölder bounds of a patch representative (boundary patch,
separated Hölder estimate) or the `C¹,β` bounds of a ball representative (interior estimate) hold for
any continuous representative there. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- Bounds of a continuous patch representative transfer to any other continuous representative on
the (open) patch. -/
theorem section2_sep_holder_transfer {n : ℕ} (β : ℝ≥0) (P : Set (EuclideanSpace ℝ (Fin n)))
    (hP : IsOpen P) (w v f : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContinuousOn w P)
    (hv : ContinuousOn v P) (hwf : w =ᵐ[volume.restrict P] f) (hvf : v =ᵐ[volume.restrict P] f)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : section3SupNorm P v + section3HolderSeminorm β P v ≤ ENNReal.ofReal M) :
    (∀ x ∈ P, |w x| ≤ M) ∧ ∀ x ∈ P, ∀ y ∈ P, |w x - w y| ≤ M * dist x y ^ (β : ℝ) := by
  have heq : Set.EqOn w v P := Measure.eqOn_open_of_ae_eq (hwf.trans hvf.symm) hP hw hv
  obtain ⟨hs, hh⟩ := section2_sep_holder_extract β P v M hM hb
  refine ⟨fun x hx => by rw [heq hx]; exact hs x hx, fun x hx y hy => ?_⟩
  rw [heq hx, heq hy]
  exact hh x hx y hy

/-- Bounds from a `C¹,β` ball representative transfer to any continuous representative. -/
theorem section2_sep_holder_transfer_ball {n : ℕ} (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (c : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) (hK : 0 ≤ K) (w wx f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContinuousOn w (Metric.ball c ρ))
    (hwx : ∀ x ∈ Metric.ball c ρ, DifferentiableAt ℝ wx x)
    (hwxC : ContinuousOn wx (Metric.ball c ρ))
    (hwf : w =ᵐ[volume.restrict (Metric.ball c ρ)] f)
    (hwxf : wx =ᵐ[volume.restrict (Metric.ball c ρ)] f)
    (hb : section2C1BetaNorm β (Metric.ball c ρ) ⟨wx, hwx⟩ ≤ ENNReal.ofReal K) :
    (∀ x ∈ Metric.ball c ρ, |w x| ≤ K) ∧ ∀ x ∈ Metric.ball c ρ, ∀ y ∈ Metric.ball c ρ,
      |w x - w y| ≤ K * (2 * ρ) ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by
  have heq : Set.EqOn w wx (Metric.ball c ρ) :=
    Measure.eqOn_open_of_ae_eq (hwf.trans hwxf.symm) Metric.isOpen_ball hw hwxC
  obtain ⟨hs, hh⟩ := section2_sep_holder_ball_bounds β hβ0 hβ1 c ρ K hK wx hwx hb
  refine ⟨fun x hx => by rw [heq hx]; exact hs x hx, fun x hx y hy => ?_⟩
  rw [heq hx, heq hy]
  exact hh x hx y hy

/-- `transfer` with an `ENNReal` bound `ofReal C * e`, `e < ⊤`. -/
theorem section2_sep_holder_transfer_ennreal {n : ℕ} (β : ℝ≥0) (P : Set (EuclideanSpace ℝ (Fin n)))
    (hP : IsOpen P) (w v f : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContinuousOn w P)
    (hv : ContinuousOn v P) (hwf : w =ᵐ[volume.restrict P] f) (hvf : v =ᵐ[volume.restrict P] f)
    (C : ℝ) (hC : 0 ≤ C) (e : ℝ≥0∞) (he : e ≠ ⊤)
    (hb : section3HolderNorm β P v ≤ ENNReal.ofReal C * e) :
    (∀ x ∈ P, |w x| ≤ C * e.toReal) ∧
      ∀ x ∈ P, ∀ y ∈ P, |w x - w y| ≤ C * e.toReal * dist x y ^ (β : ℝ) := by
  have hce : ENNReal.ofReal C * e = ENNReal.ofReal (C * e.toReal) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal he]
  rw [hce] at hb
  exact section2_sep_holder_transfer β P hP w v f hw hv hwf hvf _
    (mul_nonneg hC ENNReal.toReal_nonneg) hb

/-- `ofReal C * e = ofReal (C * e.toReal)` for finite `e` (stated abstractly, so that it can be
instantiated without unfolding `e`). -/
theorem section2_sep_holder_ofReal_mul_toReal {C : ℝ} (hC : 0 ≤ C) {e : ℝ≥0∞} (he : e ≠ ⊤) :
    ENNReal.ofReal C * e = ENNReal.ofReal (C * e.toReal) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal he]

end PaperFormalization.Internal

end
