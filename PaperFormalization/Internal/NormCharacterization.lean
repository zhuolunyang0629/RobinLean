module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false

public section

open scoped ENNReal NNReal
open PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section3SupNorm_le_iff
    {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (M : ℝ) (hM : 0 ≤ M) :
    section3SupNorm S f ≤ ENNReal.ofReal M ↔ ∀ x ∈ S, ‖f x‖ ≤ M := by
  rw [section3SupNorm, iSup_le_iff]
  constructor
  · intro h x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (h ⟨x, hx⟩)
  · intro h x
    exact ENNReal.ofReal_le_ofReal (h x.1 x.2)

@[simp] theorem section3SupNorm_empty
    {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    section3SupNorm ∅ f = 0 := by
  simp [section3SupNorm]

@[simp] theorem section3HolderSeminorm_empty
    {d : ℕ} {F : Type*} [PseudoEMetricSpace F]
    (β : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → F) :
    section3HolderSeminorm β ∅ f = 0 := by
  unfold section3HolderSeminorm
  haveI : IsEmpty (↥(∅ : Set (EuclideanSpace ℝ (Fin d)))) :=
    Set.isEmpty_coe_sort.mpr rfl
  exact eHolderNorm_of_isEmpty

theorem section3HolderSeminorm_le_iff_holderWith
    {d : ℕ} {F : Type*} [EMetricSpace F] (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (M : ℝ) (hM : 0 ≤ M) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M ↔
      HolderWith (⟨M, hM⟩ : ℝ≥0) β (fun x : S => f x) := by
  rw [section3HolderSeminorm]
  let C : ℝ≥0 := ⟨M, hM⟩
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal M := by
    dsimp [C]
    exact (ENNReal.ofReal_eq_coe_nnreal hM).symm
  change eHolderNorm β (fun x : S => f x) ≤ ENNReal.ofReal M ↔
    HolderWith C β (fun x : S => f x)
  constructor
  · intro h
    have hfin : eHolderNorm β (fun x : S => f x) < ∞ :=
      lt_of_le_of_lt h ENNReal.ofReal_lt_top
    have hmem : MemHolder β (fun x : S => f x) := eHolderNorm_lt_top.mp hfin
    have heq := hmem.coe_nnHolderNorm_eq_eHolderNorm
    have hnn : nnHolderNorm β (fun x : S => f x) ≤ C := by
      apply ENNReal.coe_le_coe.mp
      rw [heq, hcoe]
      exact h
    intro x y
    calc
      edist (f x) (f y) ≤ (nnHolderNorm β (fun x : S => f x) : ℝ≥0∞) * edist x y ^ (β : ℝ) :=
        hmem.holderWith x y
      _ ≤ (C : ℝ≥0∞) * edist x y ^ (β : ℝ) := by gcongr
  · intro h
    simpa only [hcoe] using h.eHolderNorm_le

theorem section3HolderSeminorm_le_iff_all_pairs
    {d : ℕ} {F : Type*} [EMetricSpace F] (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (M : ℝ) (hM : 0 ≤ M) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M ↔
      ∀ x y : S, edist (f x) (f y) ≤ ENNReal.ofReal M * edist x y ^ (β : ℝ) := by
  rw [section3HolderSeminorm_le_iff_holderWith β S f M hM]
  let C : ℝ≥0 := ⟨M, hM⟩
  have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal M := by
    dsimp [C]
    exact (ENNReal.ofReal_eq_coe_nnreal hM).symm
  change HolderWith C β (fun x : S => f x) ↔ _
  change (∀ x y : S, edist (f x) (f y) ≤ (C : ℝ≥0∞) *
    edist x y ^ (β : ℝ)) ↔ _
  rw [hcoe]

theorem section3HolderNorm_eq_sum
    {d : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    section3HolderNorm β S f =
      section3SupNorm S f + section3HolderSeminorm β S f := rfl

theorem section3HolderNorm_lt_top_iff
    {d : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    section3HolderNorm β S f < ∞ ↔
      section3SupNorm S f < ∞ ∧ section3HolderSeminorm β S f < ∞ := by
  unfold section3HolderNorm
  rw [ENNReal.add_lt_top]

theorem fderiv_norm_eq_gradient_norm
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  calc
    ‖fderiv ℝ f x‖ = ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (gradient f x)‖ := by rw [toDual_gradient]
    _ = ‖gradient f x‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _

open PaperFormalization.Section4

theorem section4C2HolderNorm_eq_sum
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) :
    section4C2HolderNorm σ h =
      Section3.section3SupNorm (Metric.ball 0 R) h.val +
      Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) +
      Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) +
      Section3.section3HolderSeminorm σ (Metric.ball 0 R)
        (fderiv ℝ (fderiv ℝ h.val)) := rfl

private theorem ennreal_le_sum_four (a b c d : ℝ≥0∞) :
    a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧
      c ≤ a + b + c + d ∧ d ≤ a + b + c + d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      a ≤ a + (b + c + d) := le_add_of_nonneg_right (by positivity)
      _ = a + b + c + d := by ac_rfl
  · calc
      b ≤ b + (a + c + d) := le_add_of_nonneg_right (by positivity)
      _ = a + b + c + d := by ac_rfl
  · calc
      c ≤ c + (a + b + d) := le_add_of_nonneg_right (by positivity)
      _ = a + b + c + d := by ac_rfl
  · calc
      d ≤ d + (a + b + c) := le_add_of_nonneg_right (by positivity)
      _ = a + b + c + d := by ac_rfl

theorem section4C2HolderNorm_second_le
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) :
    Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) ≤ section4C2HolderNorm σ h := by
  rw [section4C2HolderNorm_eq_sum]
  exact (ennreal_le_sum_four _ _ _ _).2.1

theorem section4C2HolderNorm_third_le
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) :
    Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) ≤
      section4C2HolderNorm σ h := by
  rw [section4C2HolderNorm_eq_sum]
  exact (ennreal_le_sum_four _ _ _ _).2.2.1

theorem section4C2HolderNorm_fourth_le
    {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h : section4C2Graph d R) :
    Section3.section3HolderSeminorm σ (Metric.ball 0 R)
      (fderiv ℝ (fderiv ℝ h.val)) ≤ section4C2HolderNorm σ h := by
  rw [section4C2HolderNorm_eq_sum]
  exact (ennreal_le_sum_four _ _ _ _).2.2.2

end PaperFormalization.Internal

end
