module

public import PaperFormalization.Internal.Section2FixedFamilyStatement
public import PaperFormalization.Internal.Section2FixedFamilyGeometry
public import PaperFormalization.Internal.Section5UHContactSidedness
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Module

/-! # Fixed-family separation

`section2_fixed_family_separation : fixed_family_separation_statement`. The radius
`r = min (η / 4) (min ρ s / 2 / 3)` depends only on `(n, β, R₀, s, B)`: `ρ` is the uniform contact-sidedness
radius of `section5_contact_sidedness` (chosen before `Q`, `h`), and `η` separates `closure (B 0)` from
`closure (B 1)` outside `B(0, min ρ s / 2)` (compactness; the contact hypothesis is decided classically).
Large `ε ≥ 2r`: `dist (D 0) (D 1) ≥ ε`. Small `ε < 2r`: both nearest points are near the contact, so the
point lies in the sidedness box and, being outside `closure (D 0 ∪ D 1)`, in the gap set. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

/-- Fixed-family separation. -/
theorem section2_fixed_family_separation : fixed_family_separation_statement := by
  intro n hn β R₀ s B hR₀ hs hsR hB_bdd hB_conn hB_c1
  obtain ⟨ρ, hρ, -, hside⟩ := section5_contact_sidedness n hn β R₀ B hR₀ hB_c1
  have hδ : 0 < min ρ s / 2 := half_pos (lt_min hρ hs)
  obtain ⟨η, hη, hnear⟩ : ∃ η : ℝ, 0 < η ∧
      (closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩
          closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} →
        ∀ p ∈ closure (B 0 : Set (EuclideanSpace ℝ (Fin n))),
          ∀ q ∈ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))), dist p q < η → ‖p‖ < min ρ s / 2) := by
    by_cases hc : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩
        closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0}
    · obtain ⟨η, hη, hn⟩ := section2_fixed_family_contact_near (hB_bdd 0).isCompact_closure
        isClosed_closure hc.le hδ
      exact ⟨η, hη, fun _ => hn⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  have hr : 0 < min (η / 4) (min ρ s / 2 / 3) := lt_min (by positivity) (by positivity)
  refine ⟨min (η / 4) (min ρ s / 2 / 3), hr, ?_⟩
  intro Q h c₁ c₂ hc₁ hc₂ hgeo hcontact hfaces ε hε a D hD hgap U x hx
  have hr₁ : min (η / 4) (min ρ s / 2 / 3) ≤ η / 4 := min_le_left _ _
  have hr₂ : min (η / 4) (min ρ s / 2 / 3) ≤ min ρ s / 2 / 3 := min_le_right _ _
  have hmρ : min ρ s ≤ ρ := min_le_left _ _
  have hms : min ρ s ≤ s := min_le_right _ _
  generalize min (η / 4) (min ρ s / 2 / 3) = r at hr hr₁ hr₂ ⊢
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hd₀, hd₁⟩ := hcon
  have hne : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))).Nonempty := fun i => by
    rw [hD i]; exact (hB_conn i).nonempty.image _
  obtain ⟨q₀, hq₀, hxq₀⟩ := (Metric.infDist_lt_iff (hne 0)).1 hd₀
  obtain ⟨q₁, hq₁, hxq₁⟩ := (Metric.infDist_lt_iff (hne 1)).1 hd₁
  have hε2 : ε < 2 * r := by
    by_contra hge
    replace hge := not_lt.mp hge
    have h1 := hgap q₀ hq₀ q₁ hq₁
    have h2 := dist_triangle q₀ x q₁
    rw [dist_comm q₀ x] at h2
    linarith
  rw [hD 0] at hq₀
  rw [hD 1] at hq₁
  obtain ⟨p₀, hp₀, hpq₀⟩ := hq₀
  obtain ⟨p₁, hp₁, hpq₁⟩ := hq₁
  have hq₀e : q₀ = a + p₀ + (ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    rw [← hpq₀, ite_eq_left (rfl : (0 : Fin 2) = 0)]
  have hq₁e : q₁ = a + p₁ + (-ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    rw [← hpq₁, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  have he1 := section2_fixed_family_e_norm Q
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  rw [hq₀e, dist_eq_norm] at hxq₀
  rw [hq₁e, dist_eq_norm] at hxq₁
  have hp01 : dist p₀ p₁ < η := by
    rw [dist_eq_norm]
    have hid : p₀ - p₁ =
        -(x - (a + p₀ + (ε / 2) • e)) + (x - (a + p₁ + (-ε / 2) • e)) - ε • e := by
      module
    rw [hid]
    have h3 : ‖ε • e‖ = ε := by rw [norm_smul, he1, mul_one, Real.norm_of_nonneg hε.le]
    have h4 := norm_sub_le (-(x - (a + p₀ + (ε / 2) • e)) + (x - (a + p₁ + (-ε / 2) • e))) (ε • e)
    have h5 := norm_add_le (-(x - (a + p₀ + (ε / 2) • e))) (x - (a + p₁ + (-ε / 2) • e))
    rw [norm_neg] at h5
    linarith
  have hp₀δ : ‖p₀‖ < min ρ s / 2 :=
    hnear hcontact p₀ (subset_closure hp₀) p₁ (subset_closure hp₁) hp01
  have hxa : ‖x - a‖ < min ρ s / 2 + 2 * r := by
    have hid : x - a = (x - (a + p₀ + (ε / 2) • e)) + p₀ + (ε / 2) • e := by abel
    rw [hid]
    have h3 : ‖(ε / 2) • e‖ = ε / 2 := by
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)]
    have h4 : ‖x - (a + p₀ + (ε / 2) • e) + p₀ + (ε / 2) • e‖ ≤
        ‖x - (a + p₀ + (ε / 2) • e)‖ + ‖p₀‖ + ‖(ε / 2) • e‖ := norm_add₃_le
    linarith
  have hy : ‖(Q (x - a)).fst‖ ≤ ‖x - a‖ := by
    rw [← LinearIsometryEquiv.norm_map Q (x - a)]; exact WithLp.norm_fst_le (x := Q (x - a))
  have ht : |(Q (x - a)).snd| ≤ ‖x - a‖ := by
    rw [← LinearIsometryEquiv.norm_map Q (x - a), ← Real.norm_eq_abs]
    exact WithLp.norm_snd_le (x := Q (x - a))
  have ht' := abs_le.mp ht
  have ht₀ : |(Q (x - a)).snd - ε / 2| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht₁ : |(Q (x - a)).snd + ε / 2| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hx.2 (section2_fixed_family_core hsR B Q h hfaces
    (hside Q h c₁ c₂ hc₁ hc₂ hgeo hcontact hfaces) ε a D hD x hx.1 (by linarith) (by linarith)
    ht₀ ht₁)

end PaperFormalization.Internal

end
