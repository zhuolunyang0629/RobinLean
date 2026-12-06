module

public import PaperFormalization.Internal.Section5UHFaceGlue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Face step of Lemma 5.5: the glued representative on `U ∪ ∂Dᵢ` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

variable {n : ℕ}

/-- One inclusion, abstract configuration. -/
theorem section5_uh_face_glue_one {Ω D D' U G8 : Set (EuclideanSpace ℝ (Fin n))}
    {ρc ε ρ L A CT Cn : ℝ} {β : ℝ≥0} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hD : IsOpen D) (hDΩ : D ⊆ Ω) (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y) (hε : 0 < ε)
    (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) (hU : IsOpen U)
    (hUdef : ∀ p ∈ Ω, p ∉ closure D → p ∉ closure D' → p ∈ U) (hUD : ∀ p ∈ U, p ∉ closure D)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcharts : ∀ b ∈ frontier D, ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart D L ρ b c R q rh rv)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hA : 0 ≤ A) (hCT : 0 ≤ CT) (hCn : 0 ≤ Cn)
    (hW : ∀ p ∈ U, (∃ d ∈ D, dist p d < 1 / 4) → Metric.infDist p (D ∪ D') < 1 / 4)
    (hv : ∀ x ∈ U, DifferentiableAt ℝ v x) (hvb : ∀ x ∈ U, |v x| ≤ A)
    (hgrad : ∀ x ∈ {x ∈ U | Metric.infDist x (D ∪ D') < 1 / 4} \ G8, ‖fderiv ℝ v x‖ ≤ CT * A)
    (hhol : ∀ x ∈ U, x ∈ closure G8 → ∀ y ∈ U, y ∈ closure G8 →
      |v x - v y| ≤ Cn * A * ‖x - y‖ ^ (β : ℝ)) :
    ContinuousOn (section5_uh_face_ext U v) (U ∪ frontier D) ∧
    section3HolderNorm β (frontier D) (section5_uh_face_ext U v) ≤
      ENNReal.ofReal ((1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
        (2 / ρ ^ (β : ℝ))) * A) := by
  have h := section5_uh_face_core (W := {x ∈ U | Metric.infDist x (D ∪ D') < 1 / 4})
    (G := closure G8) (δ := 1 / 4) (K₀ := A) (K₁ := CT * A) (K₂ := Cn * A)
    hD hΩ hDΩ hρc hcl hε hgap (by norm_num) hU hUdef hUD (fun p hp hd => ⟨hp, hW p hp hd⟩)
    (fun x hx => hx.1) hρ hL hcharts hβ hβ1 hA (mul_nonneg hCT hA) (mul_nonneg hCn hA) hv hvb
    (fun x hx hxG => hgrad x ⟨hx, fun h => hxG (subset_closure h)⟩)
    (fun x hx hxG y hy hyG => hhol x hx.1 hxG y hy.1 hyG) isClosed_closure
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  have hρβ : 0 < ρ ^ (β : ℝ) := Real.rpow_pos_of_pos hρ _
  rw [show 2 * (CT * A) * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * A * (1 + L) ^ (β : ℝ) =
      (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ)) * A by ring,
    show 2 * A / ρ ^ (β : ℝ) = 2 / ρ ^ (β : ℝ) * A by ring, ← max_mul_of_nonneg _ _ hA]
  ring

/-- Both inclusions: the glued representative. -/
theorem section5_uh_face_glue {Ω G4 G8 : Set (EuclideanSpace ℝ (Fin n))}
    {D : Fin 2 → Set (EuclideanSpace ℝ (Fin n))}
    {ρc ε ρ L A CT Cn : ℝ} {β : ℝ≥0} {S : ℝ≥0∞} {v vP g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hD : ∀ i, IsOpen (D i)) (hDΩ : ∀ i, D i ⊆ Ω) (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D 0 ∪ D 1, ∀ y ∈ frontier Ω, ρc ≤ dist x y) (hε : 0 < ε)
    (hgap : ∀ x ∈ D 0, ∀ y ∈ D 1, ε ≤ dist x y) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcharts : ∀ i, ∀ b ∈ frontier (D i), ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart (D i) L ρ b c R q rh rv)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hA : 0 ≤ A) (hS : S = ENNReal.ofReal A) (hCT : 0 ≤ CT) (hCn : 0 ≤ Cn)
    (hG84 : G8 ⊆ G4) (hG4U : G4 ⊆ Ω \ closure (D 0 ∪ D 1))
    (hv : ∀ x ∈ Ω \ closure (D 0 ∪ D 1), DifferentiableAt ℝ v x)
    (hvae : v =ᵐ[volume.restrict (Ω \ closure (D 0 ∪ D 1))] g)
    (hvb : ∀ x ∈ Ω \ closure (D 0 ∪ D 1), |v x| ≤ A)
    (hgrad : ∀ x ∈ {x ∈ Ω \ closure (D 0 ∪ D 1) | Metric.infDist x (D 0 ∪ D 1) < 1 / 4} \ G8,
      ‖fderiv ℝ v x‖ ≤ CT * A)
    (hvP : ContinuousOn vP (Ω \ closure (D 0 ∪ D 1)))
    (hvPae : vP =ᵐ[volume.restrict (Ω \ closure (D 0 ∪ D 1))] g)
    (hvPhol : section3HolderNorm β G4 vP ≤ ENNReal.ofReal Cn * S) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn w ((Ω \ closure (D 0 ∪ D 1)) ∪ frontier (D i))) ∧
      w =ᵐ[volume.restrict (Ω \ closure (D 0 ∪ D 1))] g ∧
      ∀ i, section3HolderNorm β (frontier (D i)) w ≤
        ENNReal.ofReal (1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
          (2 / ρ ^ (β : ℝ))) * S := by
  set U := Ω \ closure (D 0 ∪ D 1) with hUdef
  have hU : IsOpen U := hΩ.sdiff isClosed_closure
  have hvc : ContinuousOn v U := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have heq : Set.EqOn v vP U := Measure.eqOn_open_of_ae_eq (hvae.trans hvPae.symm) hU hvc hvP
  have hP4 := section5_uh_face_holder_pointwise (mul_nonneg hCn hA)
    (hvPhol.trans_eq (by rw [hS, ← ENNReal.ofReal_mul hCn]))
  have h4 : ∀ x ∈ G4, ∀ y ∈ G4, |v x - v y| ≤ Cn * A * ‖x - y‖ ^ (β : ℝ) := by
    intro x hx y hy
    rw [heq (hG4U hx), heq (hG4U hy)]
    exact hP4 x hx y hy
  have hhol := section5_uh_face_holder_closure hU hvc h4
  have hhol8 : ∀ x ∈ U, x ∈ closure G8 → ∀ y ∈ U, y ∈ closure G8 →
      |v x - v y| ≤ Cn * A * ‖x - y‖ ^ (β : ℝ) := fun x hx hxG y hy hyG =>
    hhol x hx (closure_mono hG84 hxG) y hy (closure_mono hG84 hyG)
  have hcl' : closure (D 0 ∪ D 1) = closure (D 0) ∪ closure (D 1) := closure_union
  have hgap' : ∀ x ∈ D 1, ∀ y ∈ D 0, ε ≤ dist x y := fun x hx y hy => by
    rw [dist_comm]; exact hgap y hy x hx
  have hone0 : ContinuousOn (section5_uh_face_ext U v) (U ∪ frontier (D 0)) ∧
      section3HolderNorm β (frontier (D 0)) (section5_uh_face_ext U v) ≤
        ENNReal.ofReal ((1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
          (2 / ρ ^ (β : ℝ))) * A) := by
    refine section5_uh_face_glue_one (D' := D 1) hΩ (hD 0) (hDΩ 0) hρc
      (fun x hx => hcl x (Or.inl hx)) hε hgap hU ?_ ?_ hρ hL (hcharts 0) hβ hβ1 hA hCT hCn ?_ hv hvb
      hgrad hhol8
    · intro p hp h0 h1; exact ⟨hp, by rw [hcl']; rintro (h | h) <;> contradiction⟩
    · intro p hp h; exact hp.2 (closure_mono Set.subset_union_left h)
    · intro p hp hd
      obtain ⟨d, hd, hpd⟩ := hd
      exact (Metric.infDist_le_dist_of_mem (Or.inl hd)).trans_lt hpd
  have hone1 : ContinuousOn (section5_uh_face_ext U v) (U ∪ frontier (D 1)) ∧
      section3HolderNorm β (frontier (D 1)) (section5_uh_face_ext U v) ≤
        ENNReal.ofReal ((1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
          (2 / ρ ^ (β : ℝ))) * A) := by
    refine section5_uh_face_glue_one (D' := D 0) hΩ (hD 1) (hDΩ 1) hρc
      (fun x hx => hcl x (Or.inr hx)) hε hgap' hU ?_ ?_ hρ hL (hcharts 1) hβ hβ1 hA hCT hCn ?_ hv hvb
      (fun x hx => hgrad x (by rwa [Set.union_comm (D 1)] at hx)) hhol8
    · intro p hp h1 h0; exact ⟨hp, by rw [hcl']; rintro (h | h) <;> contradiction⟩
    · intro p hp h; exact hp.2 (closure_mono Set.subset_union_right h)
    · intro p hp hd
      obtain ⟨d, hd, hpd⟩ := hd
      exact (Metric.infDist_le_dist_of_mem (Or.inl hd)).trans_lt hpd
  have hone : ∀ i, ContinuousOn (section5_uh_face_ext U v) (U ∪ frontier (D i)) ∧
      section3HolderNorm β (frontier (D i)) (section5_uh_face_ext U v) ≤
        ENNReal.ofReal ((1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
          (2 / ρ ^ (β : ℝ))) * A) := Fin.forall_fin_two.2 ⟨hone0, hone1⟩
  refine ⟨section5_uh_face_ext U v, fun i => (hone i).1, ?_, fun i => ?_⟩
  · refine (Filter.EventuallyEq.trans ?_ hvae)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact section5_uh_face_ext_of_mem v hx
  · have hρβ : 0 < ρ ^ (β : ℝ) := Real.rpow_pos_of_pos hρ _
    have hC0 : 0 ≤ 1 + max (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
        (2 / ρ ^ (β : ℝ)) := by
      have h2 : 0 ≤ 2 / ρ ^ (β : ℝ) := div_nonneg zero_le_two hρβ.le
      have h3 := le_max_right (2 * CT * (1 + L) * ρ ^ (1 - (β : ℝ)) + Cn * (1 + L) ^ (β : ℝ))
        (2 / ρ ^ (β : ℝ))
      linarith
    refine (hone i).2.trans (le_of_eq ?_)
    rw [hS, ← ENNReal.ofReal_mul hC0]

end PaperFormalization.Internal
