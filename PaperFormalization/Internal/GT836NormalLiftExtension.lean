module

public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Bounded Hölder extension of local normal data -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- Bounded scalar Hölder data extend with the same Hölder and value constants.
The McShane infimum is clipped to the original value interval. -/
theorem gt836_bounded_holder_extension
    {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : s.Nonempty)
    {β K : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {h : X → ℝ} (hh : HolderOnWith K β h s) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ s, |h x| ≤ B) :
    ∃ H : X → ℝ, HolderWith K β H ∧ Set.EqOn h H s ∧ ∀ x, |H x| ≤ B := by
  have : Nonempty s := hs.to_subtype
  let g : X → ℝ := fun y => ⨅ x : s, h x + K * (dist y x) ^ (β : ℝ)
  have hb : ∀ y : X, BddBelow (Set.range fun x : s => h x + K * (dist y x) ^ (β : ℝ)) := by
    intro y
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hB x x.property)).1.trans
      (le_add_of_nonneg_right (mul_nonneg K.coe_nonneg (Real.rpow_nonneg dist_nonneg _)))
  have htri (x y z : X) :
      (dist x z) ^ (β : ℝ) ≤ (dist y z) ^ (β : ℝ) + (dist x y) ^ (β : ℝ) := by
    calc
      (dist x z) ^ (β : ℝ) ≤ (dist y z + dist x y) ^ (β : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (by simpa only [add_comm] using dist_triangle x y z)
          β.coe_nonneg
      _ ≤ (dist y z) ^ (β : ℝ) + (dist x y) ^ (β : ℝ) :=
        Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg β.coe_nonneg hβ1
  have hE : Set.EqOn h g s := by
    intro x hx
    apply le_antisymm
    · apply le_ciInf
      intro y
      have hd := hh.dist_le hx y.property
      rw [Real.dist_eq] at hd
      linarith only [hd, le_abs_self (h x - h y)]
    · have ht := ciInf_le (hb x) (⟨x, hx⟩ : s)
      simpa only [dist_self, Real.zero_rpow (show (β : ℝ) ≠ 0 from ne_of_gt hβ),
        mul_zero, add_zero] using ht
  have hgadd (x y : X) : g x ≤ g y + K * (dist x y) ^ (β : ℝ) := by
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add]
    calc
      g x ≤ h z + K * (dist x z) ^ (β : ℝ) := ciInf_le (hb x) z
      _ ≤ h z + K * ((dist y z) ^ (β : ℝ) + (dist x y) ^ (β : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (htri x y z) K.coe_nonneg)
      _ = h z + K * (dist y z) ^ (β : ℝ) + K * (dist x y) ^ (β : ℝ) := by ring
  have hg : HolderWith K β g := by
    intro x y
    have hxy := hgadd x y
    have hyx := hgadd y x
    rw [dist_comm y x] at hyx
    have hd : dist (g x) (g y) ≤ K * (dist x y) ^ (β : ℝ) := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hxy, hyx]
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hd
  let clip : ℝ → ℝ := fun z => max (-B) (min B z)
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.const_min B).const_max (-B)
  refine ⟨clip ∘ g, ?_, ?_, ?_⟩
  · simpa only [NNReal.coe_one, one_mul, NNReal.rpow_one] using hclip.holderWith.comp hg
  · intro x hx
    change h x = max (-B) (min B (g x))
    rw [← hE hx, min_eq_right (abs_le.mp (hB x hx)).2,
      max_eq_right (abs_le.mp (hB x hx)).1]
  · intro x
    change |max (-B) (min B (g x))| ≤ B
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith only [hB0]) (min_le_left _ _)⟩

/-- Local plane data with finite displayed norm admit a bounded global,
normal-constant Hölder extension, without taking values at the open disk's rim. -/
theorem gt836_local_datum_extension
    (n : ℕ) (j : Fin n) (β : ℝ≥0) (r : ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    let E := EuclideanSpace ℝ (Fin n)
    let T : Set E := {x ∈ Metric.ball (0 : E) (2 * r) | x j = 0}
    ∀ h : E → ℝ, ContinuousOn h T →
    let N := (⨆ x : T, ENNReal.ofReal |h x|) + eHolderNorm β (fun x : T => h x)
    N < ⊤ → ∃ H : E → ℝ,
      HolderWith N.toNNReal β H ∧ (∀ x, |H x| ≤ N.toReal) ∧
      (∀ x, H (gt836_normalProjection n j x) = H x) ∧
      (∀ x ∈ Metric.ball (0 : E) r, x j = 0 → H x = h x) := by
  dsimp only
  intro h _hcont hfinite
  let T : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Metric.ball 0 (2 * r) | x j = 0}
  let N := (⨆ x : T, ENNReal.ofReal |h x|) + eHolderNorm β (fun x : T => h x)
  have hN : N ≠ ⊤ := ne_of_lt hfinite
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ T := by
    constructor
    · simpa only [Metric.mem_ball, dist_self] using (mul_pos (by norm_num : (0:ℝ)<2) hr)
    · rfl
  have hnorm : eHolderNorm β (fun x : T => h x) ≤ N := le_add_self
  have hmem : MemHolder β (fun x : T => h x) :=
    eHolderNorm_lt_top.mp (lt_of_le_of_lt hnorm hfinite)
  have hconst : nnHolderNorm β (fun x : T => h x) ≤ N.toNNReal := by
    have hle := coe_nnHolderNorm_le_eHolderNorm.trans hnorm
    have hreal := ENNReal.toNNReal_mono hN hle
    simpa only [ENNReal.toNNReal_coe] using hreal
  have hholder : HolderOnWith N.toNNReal β h T :=
    HolderWith.restrict_iff.mp (hmem.holderWith.mono hconst)
  have hsup : ∀ x ∈ T, |h x| ≤ N.toReal := by
    intro x hx
    apply (ENNReal.ofReal_le_iff_le_toReal hN).mp
    have hs : ENNReal.ofReal |h x| ≤ ⨆ y : T, ENNReal.ofReal |h y| :=
      le_iSup_of_le (⟨x, hx⟩ : T) le_rfl
    exact hs.trans le_self_add
  refine (gt836_bounded_holder_extension ⟨0, hzero⟩ hβ hβ1.le hholder
    ENNReal.toReal_nonneg hsup).elim fun H hH => ?_
  let P := gt836_normalProjection n j
  have hP : HolderWith 1 1 P := (gt836_normalProjection_lipschitz n j).holderWith
  refine ⟨H ∘ P, ?_, ?_, ?_, ?_⟩
  · simpa only [NNReal.one_rpow, mul_one] using hH.1.comp hP
  · intro x
    exact hH.2.2 (P x)
  · intro x
    change H (P (P x)) = H (P x)
    have hp0 : (P x) j = 0 := by simp only [P, gt836_normalProjection_apply, ↓reduceIte]
    rw [gt836_normalProjection_eq_self n j (P x) hp0]
  · intro x hx hxj
    have hxT : x ∈ T := ⟨Metric.ball_subset_ball (by linarith only [hr]) hx, hxj⟩
    change H (P x) = h x
    rw [gt836_normalProjection_eq_self n j x hxj]
    exact (hH.2.1 hxT).symm

end PaperFormalization.Internal

end
