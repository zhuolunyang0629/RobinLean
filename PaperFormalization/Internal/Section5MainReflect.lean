module

public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainReflectAux
public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section2RegSupNormsGeometry
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.FinCases

/-! # Theorems 1.1 / 1.5: reflection invariance of the inclusion set

`section5_inclusion_reflection_invariant` proves `inclusion_reflection_invariant_statement`: `refl` maps
`Uᶜ = Ωᶜ ∪ closure D` onto itself, `Ωᶜ` and `closure D` are disjoint closed sets (clearance), each `closure Dᵢ` is
connected and contains a reflection-fixed point (contact), so `refl (closure D) = closure D`; the frontiers of the
Lipschitz domains `Dᵢ` are Lebesgue-null and `refl` preserves volume, whence the a.e. statement. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology

open PaperFormalization

namespace PaperFormalization.Internal

/-- Reflection invariance of `U` forces reflection invariance of the closed inclusion set,
hence `refl x ∈ D₀ ∪ D₁` for a.e. `x ∈ D₀ ∪ D₁`. -/
theorem section5_inclusion_reflection_invariant : inclusion_reflection_invariant_statement := by
  intro n ε hε a Q B D Ω hB_bounded hB_conn hcontact hplacement hD_lip hD_inside hclearance U j refl hU
  have hn : 2 ≤ n := by have := j.isLt; omega
  have hrefl : ∀ x, refl x = a + section5ReflL Q j (x - a) := fun x => section5Refl_eq a Q j x
  have hreflfun : refl = fun x => a + section5ReflL Q j (x - a) := funext hrefl
  have hinv : ∀ x, refl (refl x) = x := fun x => section5_reflect_invol a Q j x
  have hcont : Continuous refl := by
    rw [hreflfun]
    exact continuous_const.add ((section5ReflL Q j).continuous.comp (continuous_id.sub continuous_const))
  have hVΩ : (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 ⊆ Ω :=
    Set.union_subset (hD_inside 0) (hD_inside 1)
  have hKΩ : closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) ⊆ Ω :=
    section5_reflect_closure_subset Ω.isOpen hVΩ hclearance
  have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hcontact]; exact Set.mem_singleton 0
  have hpiece : ∀ i : Fin 2, ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
      refl x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro i
    have hTcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) :=
      (continuous_const.add continuous_id).add continuous_const
    have hDconn : IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hplacement i]; exact (hB_conn i).image _ hTcont.continuousOn
    have hDi : closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      apply closure_mono
      fin_cases i
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    have h0i : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (B i : Set (EuclideanSpace ℝ (Fin n))) := by
      fin_cases i
      · exact h0mem.1
      · exact h0mem.2
    have hp : a + (0 : EuclideanSpace ℝ (Fin n)) + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) ∈
        closure (D i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hplacement i]
      exact image_closure_subset_closure_image hTcont ⟨0, h0i, rfl⟩
    have hfix : refl (a + (0 : EuclideanSpace ℝ (Fin n)) + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) =
        a + (0 : EuclideanSpace ℝ (Fin n)) + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) :=
      section5_reflect_fix a Q j (if i = 0 then ε / 2 else -ε / 2)
    have hsub : refl '' closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ ∪ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxU : x ∉ U := fun h => h.2 (hDi hx)
      have hrxU : refl x ∉ U := fun h => hxU ((hU x).2 h)
      by_cases hΩx : refl x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · right
        by_contra hc
        exact hrxU ⟨hΩx, hc⟩
      · left; exact hΩx
    have hS := section5_reflect_preconnected_subset
      ((hDconn.isPreconnected.closure).image refl hcont.continuousOn)
      Ω.isOpen.isClosed_compl isClosed_closure
      (Set.disjoint_left.2 fun x hx hxK => hx (hKΩ hxK)) hsub
      ⟨_, ⟨_, hp, hfix⟩, hDi hp⟩
    intro x hx
    exact hS ⟨x, hx, rfl⟩
  have hkey : ∀ x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      refl x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro x hx
    rw [closure_union] at hx
    rcases hx with hx | hx
    · exact hpiece 0 x hx
    · exact hpiece 1 x hx
  refine ⟨fun x => ⟨hkey x, fun h => ?_⟩, ?_⟩
  · have h2 := hkey (refl x) h
    rwa [hinv x] at h2
  · have hnull : volume (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
        frontier (D 1 : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
      section2_interface_volume_zero n hn D hD_lip
    have hpre : volume (refl ⁻¹' (frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪
        frontier (D 1 : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
      rw [hreflfun]
      exact (section5Refl_measurePreserving a Q j).quasiMeasurePreserving.preimage_null hnull
    have hae := measure_eq_zero_iff_ae_notMem.1 hpre
    rw [ae_restrict_iff' ((D 0).isOpen.union (D 1).isOpen).measurableSet]
    filter_upwards [hae] with x hx hxV
    have hK := hkey x (subset_closure hxV)
    rw [closure_union] at hK
    rcases hK with h0 | h1
    · left
      by_contra hc
      apply hx
      left
      rw [frontier, (D 0).isOpen.interior_eq]
      exact ⟨h0, hc⟩
    · right
      by_contra hc
      apply hx
      right
      rw [frontier, (D 1).isOpen.interior_eq]
      exact ⟨h1, hc⟩

end PaperFormalization.Internal

end
