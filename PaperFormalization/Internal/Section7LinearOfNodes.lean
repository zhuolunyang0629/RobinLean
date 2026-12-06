module

public import PaperFormalization.Internal.Section7LinearStatements
public import PaperFormalization.Internal.Section7LinearReflBasic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 7, Lemma 7.3: `linear_lower_statement` from the two top-level contracts

Node ODD (`j = i₁`, `s = -1`, `g = x₁`) gives oddness of both phases; Node POS gives the lower bounds on
`{x₁ ≥ 0}`; the upper bounds on `{x₁ ≤ 0}` follow by transporting those through the measure-preserving
reflection `R`, which maps `U` and each `D i` onto themselves. The configuration facts used here are the
reflection invariance and connectedness of the balls. -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

/-- **Lemma 7.3 from Nodes ODD and POS.** -/
theorem linear_lower_of_nodes (hodd : section7_linear_reflection_statement)
    (hpos : section7_linear_positive_half_statement) : linear_lower_statement := by
  intro n hn γ hγ hγ1 k hk ε hε hε4 i₁ iₙ eₙ Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap_value U SΩ φ hφ u hu
  have hne : i₁ ≠ iₙ := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = n - 1 at h'
    omega
  have hΩR : ∀ x, gt836ReflectionIsometry i₁ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun x =>
    gt836ReflectionIsometry_mem_ball i₁ 5 x
  have hDR : ∀ i x, gt836ReflectionIsometry i₁ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i x =>
    section7_linear_refl_mem_ball_axis hne _ 1 x
  have hconnΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 5).isConnected
      (Metric.nonempty_ball.2 (by norm_num))
  have hconnD : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i =>
    (convex_ball _ (1 : ℝ)).isConnected (Metric.nonempty_ball.2 one_pos)
  have hg : ∀ x : EuclideanSpace ℝ (Fin n),
      (fun y : EuclideanSpace ℝ (Fin n) => y i₁) (gt836ReflectionIsometry i₁ x) =
        -1 * (fun y : EuclideanSpace ℝ (Fin n) => y i₁) x := fun x => by
    simp only [gt836ReflectionIsometry_apply, ite_true, neg_one_mul]
  obtain ⟨o1, o2, o3, o4⟩ := hodd n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance ⟨ε, hε, hgap_value⟩ hconnΩ hconnD γ hγ k hk i₁ (-1) (Or.inr rfl) hΩR hDR φ
    (fun y => y i₁) hg hφ u hu
  have o1' : ∀ᵐ x ∂volume.restrict U,
      u.val.fst.fst (gt836ReflectionIsometry i₁ x) = -u.val.fst.fst x :=
    o1.mono fun x hx => hx.trans (neg_one_mul _)
  have o2' : ∀ᵐ x ∂volume.restrict U,
      u.val.fst.snd (gt836ReflectionIsometry i₁ x) =
        -gt836ReflectionIsometry i₁ (u.val.fst.snd x) :=
    o2.mono fun x hx => hx.trans (neg_one_smul ℝ _)
  have o3' : ∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      u.val.snd.fst (gt836ReflectionIsometry i₁ x) = -u.val.snd.fst x :=
    o3.mono fun x hx => hx.trans (neg_one_mul _)
  have o4' : ∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      u.val.snd.snd (gt836ReflectionIsometry i₁ x) =
        -gt836ReflectionIsometry i₁ (u.val.snd.snd x) :=
    o4.mono fun x hx => hx.trans (neg_one_smul ℝ _)
  obtain ⟨p1, p2⟩ := hpos n hn γ hγ hγ1 k hk ε hε hε4 hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap_value φ hφ u hu o1' o2' o3' o4'
  have hRi : ∀ x : EuclideanSpace ℝ (Fin n), gt836ReflectionIsometry i₁ x i₁ = -x i₁ := fun x => by
    simp only [gt836ReflectionIsometry_apply, ite_true]
  have hUR : ∀ x, gt836ReflectionIsometry i₁ x ∈ U ↔ x ∈ U := fun x =>
    section7_linear_refl_mem_sdiff i₁ _ (fun i => (D i : Set (EuclideanSpace ℝ (Fin n)))) hΩR hDR x
  have hUm : MeasurableSet U :=
    (Ω.isOpen.sdiff isClosed_closure).measurableSet
  have hmpU := section7_linear_refl_measurePreserving i₁ hUm hUR
  refine ⟨p1, p2, ?_, ?_⟩
  · have p1R := hmpU.quasiMeasurePreserving.ae p1
    filter_upwards [p1R, o1'] with x h1 h2 hx
    rw [hRi, h2] at h1
    linarith [h1 (by linarith)]
  · intro i
    have hDm : MeasurableSet (D i : Set (EuclideanSpace ℝ (Fin n))) := (D i).isOpen.measurableSet
    have hmpD := section7_linear_refl_measurePreserving i₁ hDm (hDR i)
    have p2R := hmpD.quasiMeasurePreserving.ae (p2 i)
    have hsub : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
      intro x hx
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    have o3i := ae_restrict_of_ae_restrict_of_subset hsub o3'
    filter_upwards [p2R, o3i] with x h1 h2 hx
    rw [hRi, h2, neg_div] at h1
    linarith [h1 (by linarith)]

end PaperFormalization.Internal

end
