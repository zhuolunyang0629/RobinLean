module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic
import PaperFormalization.Internal.WeakGradientZeroConstantLocal
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Bases

/-!
# Zero weak gradient on a connected open set

Local almost-everywhere constants agree on overlaps. Connectedness identifies
their values, and a countable subcover combines the local almost-everywhere
identities on the whole domain.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open Set Metric
open scoped Topology
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- A function with zero weak gradient on a connected open set is almost
everywhere equal to a constant there. -/
theorem exists_ae_eq_const_of_has_weak_gradient_on_zero
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : has_weak_gradient_on Ω u (fun _ ↦ 0)) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ c := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let V := {x : E // x ∈ (Ω : Set E)}
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hlocal (x : V) :
      ∃ r c : ℝ, 0 < r ∧ Metric.ball (x : E) r ⊆ (Ω : Set E) ∧
        u =ᵐ[volume.restrict (Metric.ball (x : E) r)] fun _ => c :=
    exists_ae_eq_const_on_ball_of_has_weak_gradient_on_zero hu x x.property
  choose r c hr hball heq using hlocal
  let xbase : V := ⟨x₀, hx₀⟩
  have hcenters {a b : V} (hb : (b : E) ∈ Metric.ball (a : E) (r a)) :
      c b = c a := by
    exact (eq_of_ae_eq_const_on_open_inter
      isOpen_ball isOpen_ball ⟨(b : E), hb, Metric.mem_ball_self (hr b)⟩
      (heq a) (heq b)).symm
  let U : Set E :=
    ⋃ a : {a : V // c a = c xbase}, Metric.ball (a.val : E) (r a.val)
  let W : Set E :=
    ⋃ a : {a : V // c a ≠ c xbase}, Metric.ball (a.val : E) (r a.val)
  have hUopen : IsOpen U := by
    exact isOpen_iUnion fun _ => isOpen_ball
  have hWopen : IsOpen W := by
    exact isOpen_iUnion fun _ => isOpen_ball
  have hcover : (Ω : Set E) ⊆ U ∪ W := by
    intro z hz
    let zΩ : V := ⟨z, hz⟩
    by_cases hzc : c zΩ = c xbase
    · exact Or.inl (mem_iUnion.mpr ⟨⟨zΩ, hzc⟩, Metric.mem_ball_self (hr zΩ)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨zΩ, hzc⟩, Metric.mem_ball_self (hr zΩ)⟩)
  have hdisjoint : Disjoint U W := by
    apply Set.disjoint_left.mpr
    intro z hzU hzW
    obtain ⟨a, ha⟩ := mem_iUnion.mp hzU
    obtain ⟨b, hb⟩ := mem_iUnion.mp hzW
    have hab : c a.val = c b.val :=
      eq_of_ae_eq_const_on_open_inter isOpen_ball isOpen_ball
        ⟨z, ha, hb⟩ (heq a.val) (heq b.val)
    exact b.property (hab.symm.trans a.property)
  have hxbaseU : (xbase : E) ∈ U :=
    mem_iUnion.mpr ⟨⟨xbase, rfl⟩, Metric.mem_ball_self (hr xbase)⟩
  have hnotW : ¬ (Ω : Set E) ⊆ W := by
    intro hΩW
    exact (Set.disjoint_left.mp hdisjoint) hxbaseU (hΩW xbase.property)
  have hΩU : (Ω : Set E) ⊆ U :=
    (hΩ.isPreconnected.subset_or_subset hUopen hWopen hdisjoint hcover).resolve_right hnotW
  have hcglobal (z : V) : c z = c xbase := by
    have hzU : (z : E) ∈ U := hΩU z.property
    obtain ⟨a, hza⟩ := mem_iUnion.mp hzU
    exact (hcenters hza).trans a.property
  obtain ⟨T, hT, hTcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun z : V => Metric.ball (z : E) (r z)) (fun _ => isOpen_ball)
  have hAll : (⋃ z : V, Metric.ball (z : E) (r z)) = (Ω : Set E) := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨z, hz⟩
      exact hball z hz
    · intro hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  have hcoverT : (Ω : Set E) ⊆ ⋃ z ∈ T, Metric.ball (z : E) (r z) := by
    rw [hTcover, hAll]
  have hAEunion :
      u =ᵐ[volume.restrict (⋃ z ∈ T, Metric.ball (z : E) (r z))] fun _ => c xbase := by
    change ∀ᵐ y ∂volume.restrict (⋃ z ∈ T, Metric.ball (z : E) (r z)),
      u y = c xbase
    rw [ae_restrict_biUnion_iff (fun z : V => Metric.ball (z : E) (r z)) hT
      (fun y => u y = c xbase)]
    intro z hzT
    have hc : (fun _ : E => c z) =ᵐ[
        volume.restrict (Metric.ball (z : E) (r z))] fun _ => c xbase :=
      Filter.Eventually.of_forall fun _ => hcglobal z
    exact (heq z).trans hc
  exact ⟨c xbase, ae_restrict_of_ae_restrict_of_subset hcoverT hAEunion⟩

end PaperFormalization.Internal
