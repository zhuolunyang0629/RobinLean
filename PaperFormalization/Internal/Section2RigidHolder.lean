module

public import PaperFormalization.Internal.Section2RigidBase
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3SupNorm

/-! # Hölder and supremum norms under rigid placement -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal
open PaperFormalization

namespace PaperFormalization.Internal

private noncomputable def rigidSetEquiv {n : ℕ} (R : RigidE n ≃ₗᵢ[ℝ] RigidE n) (a : RigidE n)
    (S : Set (RigidE n)) : {x // x ∈ S} ≃ {y // y ∈ (fun x => R x + a) '' S} :=
  Equiv.Set.image (fun x => R x + a) S (by
    intro x y hxy
    exact R.injective (add_right_cancel hxy))

private theorem rigidSetEquiv_apply {n : ℕ} (R : RigidE n ≃ₗᵢ[ℝ] RigidE n)
    (a : RigidE n) (S : Set (RigidE n)) (x : {x // x ∈ S}) :
    (rigidSetEquiv R a S x : RigidE n) = R x + a := rfl

theorem section2_rigid_holder : ∀
    (n : ℕ) (β : ℝ≥0) (R : RigidE n ≃ₗᵢ[ℝ] RigidE n) (a : RigidE n)
    (S : Set (RigidE n)) (f : RigidE n → ℝ),
  Section3.section3HolderSeminorm β ((fun x => R x + a) '' S) f =
    Section3.section3HolderSeminorm β S (fun x => f (R x + a)) ∧
  Section3.section3SupNorm ((fun x => R x + a) '' S) f =
    Section3.section3SupNorm S (fun x => f (R x + a)) := by
  intro n β R a S f
  let T : Set (RigidE n) := (fun x => R x + a) '' S
  have hdist (x y : RigidE n) : edist (R x + a) (R y + a) = edist x y := by
    have h := (rigidPlacementIso R a).isometry.edist_eq x y
    simpa only [rigidPlacementIso_apply] using h
  let e := rigidSetEquiv R a S
  have happly (x : {x // x ∈ S}) : (e x : RigidE n) = R x + a := by
    exact rigidSetEquiv_apply R a S x
  have hHolder (C : ℝ≥0) :
      HolderWith C β (fun x : T => f x) ↔
        HolderWith C β (fun x : {x // x ∈ S} => f (R x + a)) := by
    constructor
    · intro h x y
      have hxy := h (e x) (e y)
      simpa only [happly, Subtype.edist_eq, hdist] using hxy
    · intro h x y
      obtain ⟨x₀, hx₀, hxval⟩ := x.2
      obtain ⟨y₀, hy₀, hyval⟩ := y.2
      let xs : {x // x ∈ S} := ⟨x₀, hx₀⟩
      let ys : {x // x ∈ S} := ⟨y₀, hy₀⟩
      have hxy := h xs ys
      calc
        edist (f x) (f y) = edist (f (R x₀ + a)) (f (R y₀ + a)) := by
          rw [← hxval, ← hyval]
        _ ≤ (C : ℝ≥0∞) * edist xs ys ^ (β : ℝ) := hxy
        _ = (C : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
          rw [Subtype.edist_eq, Subtype.edist_eq, ← hxval, ← hyval, hdist]
  have hsemi :
      Section3.section3HolderSeminorm β ((fun x => R x + a) '' S) f =
        Section3.section3HolderSeminorm β S (fun x => f (R x + a)) := by
    unfold Section3.section3HolderSeminorm
    change (⨅ C : ℝ≥0, ⨅ (_ : HolderWith C β (fun x : T => f x)), (C : ℝ≥0∞)) =
      (⨅ C : ℝ≥0, ⨅ (_ : HolderWith C β (fun x : {x // x ∈ S} => f (R x + a))),
        (C : ℝ≥0∞))
    apply le_antisymm
    · refine le_iInf fun C => le_iInf fun hC => ?_
      exact iInf_le_of_le C (iInf_le_of_le ((hHolder C).mpr hC) le_rfl)
    · refine le_iInf fun C => le_iInf fun hC => ?_
      exact iInf_le_of_le C (iInf_le_of_le ((hHolder C).mp hC) le_rfl)
  have hsup :
      Section3.section3SupNorm ((fun x => R x + a) '' S) f =
        Section3.section3SupNorm S (fun x => f (R x + a)) := by
    unfold Section3.section3SupNorm
    change (⨆ x : T, ENNReal.ofReal ‖f x‖) =
      (⨆ x : {x // x ∈ S}, ENNReal.ofReal ‖f (R x + a)‖)
    calc
      (⨆ x : T, ENNReal.ofReal ‖f x‖) =
          ⨆ x : {x // x ∈ S}, ENNReal.ofReal ‖f (e x)‖ :=
        (Equiv.iSup_comp (g := fun y : T => ENNReal.ofReal ‖f y‖) e).symm
      _ = ⨆ x : {x // x ∈ S}, ENNReal.ofReal ‖f (R x + a)‖ := by
        apply iSup_congr
        intro x
        rw [happly x]
  exact ⟨hsemi, hsup⟩
end PaperFormalization.Internal

end
