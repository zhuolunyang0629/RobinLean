module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Topology.Homeomorph.Defs

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

/-! Bridge lemma: placement transport of connectedness and faces under a translation. -/

theorem section5_placement_transport : section5_placement_transport_statement := by
  intro n R₀ ε a Q h B D hBc hBf hD
  set e : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have hD' : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) • e) ''
        (B i : Set (EuclideanSpace ℝ (Fin n))) := hD
  let T : Fin 2 → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := fun i =>
    Homeomorph.addRight (a + (if i = 0 then ε / 2 else -ε / 2) • e)
  have hT : ∀ i, (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) • e) = T i := by
    intro i; funext x; simp [T]; abel
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hD' i, hT i]; exact (hBc i).image _ (T i).continuous.continuousOn
  · rw [hD' i, hT i, ← (T i).image_frontier]
    refine (Set.image_mono (hBf i)).trans' ?_
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    set c : ℝ := if i = 0 then ε / 2 else -ε / 2 with hc
    refine ⟨x - (a + c • e), ⟨?_, ?_⟩, ?_⟩
    · have : Q (x - (a + c • e)) = Q (x - a) - c • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
        rw [show x - (a + c • e) = (x - a) - c • e by abel, map_sub, map_smul, he, LinearIsometryEquiv.apply_symm_apply]
      simp only [sub_zero]; rw [this]; simpa using hx1
    · have : Q (x - (a + c • e)) = Q (x - a) - c • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
        rw [show x - (a + c • e) = (x - a) - c • e by abel, map_sub, map_smul, he, LinearIsometryEquiv.apply_symm_apply]
      simp only [sub_zero]; rw [this]
      have h2 : (if i = 0 then (0:ℝ) / 2 else -0 / 2) = 0 := by split_ifs <;> simp
      have e1 : (Q (x - a) - c • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))).fst
          = (Q (x - a)).fst := by simp
      have e2 : (Q (x - a) - c • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))).snd
          = (Q (x - a)).snd - c := by simp
      rw [e1, e2, hx2, h2]; ring
    · show x - (a + c • e) + (a + c • e) = x
      exact sub_add_cancel _ _
  · rw [hD' i]
    ext x; simp only [Set.mem_image, LinearIsometryEquiv.coe_refl, id_eq]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by abel⟩


end PaperFormalization.Internal

end
