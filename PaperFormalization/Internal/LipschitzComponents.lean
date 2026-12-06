module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Bounded
import PaperFormalization.Internal.LipschitzComponentsChart
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Components of bounded Lipschitz open sets

A bounded open set with Lipschitz boundary has finitely many connected
components, and the closures of distinct components are disjoint.
-/

set_option autoImplicit false

public section

open Set

namespace PaperFormalization.Internal

theorem finite_components_and_disjoint_closures_of_has_lipschitz_boundary
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_lipschitz : PaperFormalization.Geometry.has_lipschitz_boundary Ω) :
    Set.Finite {C : Set (EuclideanSpace ℝ (Fin d)) |
        ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), C = connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin d))) x} ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin d))) x ≠
            connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin d))) y →
          Disjoint (closure (connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin d))) x))
            (closure (connectedComponentIn (Ω : Set (EuclideanSpace ℝ (Fin d))) y)) := by
  classical
  cases d with
  | zero =>
      let E := EuclideanSpace ℝ (Fin 0)
      let U : Set E := Ω
      let components : Set (Set E) :=
        {C | ∃ x ∈ U, C = connectedComponentIn U x}
      change Set.Finite components ∧
        ∀ x ∈ U, ∀ y ∈ U, connectedComponentIn U x ≠ connectedComponentIn U y →
          Disjoint (closure (connectedComponentIn U x)) (closure (connectedComponentIn U y))
      letI : Subsingleton E := by infer_instance
      by_cases hUempty : U = ∅
      · constructor
        · have hcomp : components = ∅ := by
            ext C
            simp only [components, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨x, hx, _⟩
            simp [hUempty] at hx
          rw [hcomp]
          exact Set.finite_empty
        · intro x hx y hy hne
          simp [hUempty] at hx
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hUempty
        let C0 : Set E := connectedComponentIn U x
        have hsub : components ⊆ {C0} := by
          intro C hC
          rcases hC with ⟨y, hy, rfl⟩
          have hxy : y = x := Subsingleton.elim _ _
          subst y
          simp [C0]
        constructor
        · exact (Set.finite_singleton C0).subset hsub
        · intro x hx y hy hne
          have hxy : y = x := Subsingleton.elim _ _
          subst y
          exact (hne rfl).elim
  | succ n =>
      let E := EuclideanSpace ℝ (Fin (n + 1))
      let U : Set E := Ω
      let components : Set (Set E) :=
        {C | ∃ x ∈ U, C = connectedComponentIn U x}
      change Set.Finite components ∧
        ∀ x ∈ U, ∀ y ∈ U, connectedComponentIn U x ≠ connectedComponentIn U y →
          Disjoint (closure (connectedComponentIn U x)) (closure (connectedComponentIn U y))
      have hUopen : IsOpen U := Ω.isOpen
      let A : Set E := frontier U
      have hAcompact : IsCompact A := by
        exact hΩ_bounded.isCompact_closure.of_isClosed_subset isClosed_frontier
          (by exact frontier_subset_closure)
      have hchart (a : A) :
          ∃ W : Set E, ∃ δ : ℝ, IsOpen W ∧ IsConnected W ∧ W ⊆ U ∧
            0 < δ ∧ ∀ z ∈ U, z ∈ Metric.ball (a : E) δ → z ∈ W := by
        obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hlocal⟩ := hΩ_lipschitz a.1 a.2
        exact exists_connected_lipschitz_chart a.1 Q hr hφ0 hφ hlocal
      choose W δ hWopen hWconn hWsub hδ hloc using hchart
      obtain ⟨I, hcover⟩ := hAcompact.elim_nhds_subcover'
        (fun a ha => Metric.ball a (δ ⟨a, ha⟩))
        (fun a ha => Metric.ball_mem_nhds a (hδ ⟨a, ha⟩))
      let p : A → E := fun a => Classical.choose (hWconn a).nonempty
      have hp (a : A) : p a ∈ W a := Classical.choose_spec (hWconn a).nonempty
      let rep (a : A) : Set E := connectedComponentIn U (p a)
      have hrepresent (x : E) (hx : x ∈ U) :
          ∃ a ∈ I, connectedComponentIn U x = rep a := by
        let C : Set E := connectedComponentIn U x
        have hxC : x ∈ C := mem_connectedComponentIn hx
        have hCopen : IsOpen C := hUopen.connectedComponentIn
        have hCsubset : C ⊆ U := connectedComponentIn_subset U x
        have hCbounded : Bornology.IsBounded C := hΩ_bounded.subset hCsubset
        have hCneuniv : C ≠ Set.univ := by
          intro hCuniv
          have hUnivBounded : Bornology.IsBounded (Set.univ : Set E) := by
            simpa [hCuniv] using hCbounded
          exact NormedSpace.unbounded_univ ℝ E hUnivBounded
        obtain ⟨c, hcfrontC⟩ :=
          (nonempty_frontier_iff.mpr ⟨⟨x, hxC⟩, hCneuniv⟩)
        have hccl : c ∈ closure C := frontier_subset_closure hcfrontC
        have hcnotC : c ∉ C := by
          rw [hCopen.frontier_eq] at hcfrontC
          exact hcfrontC.2
        have hcclU : c ∈ closure U := closure_mono hCsubset hccl
        have hcnotU : c ∉ U := by
          intro hcU
          let D := connectedComponentIn U c
          have hDopen : IsOpen D := hUopen.connectedComponentIn
          have hcD : c ∈ D := mem_connectedComponentIn hcU
          obtain ⟨u, huD, huC⟩ := mem_closure_iff.mp hccl D hDopen hcD
          have hCu : C = connectedComponentIn U u := connectedComponentIn_eq huC
          have hDu : D = connectedComponentIn U u := connectedComponentIn_eq huD
          have hCD : C = D := hCu.trans hDu.symm
          exact hcnotC (hCD.symm ▸ hcD)
        have hcA : c ∈ A := by
          change c ∈ frontier U
          rw [hUopen.frontier_eq]
          exact ⟨hcclU, hcnotU⟩
        obtain ⟨a, haI, hca⟩ := Set.mem_iUnion₂.mp (hcover hcA)
        obtain ⟨u, huBall, huC⟩ :=
          mem_closure_iff.mp hccl (Metric.ball a (δ a)) Metric.isOpen_ball hca
        have huU : u ∈ U := connectedComponentIn_subset U x huC
        have huW : u ∈ W a := hloc a u huU huBall
        have hWtoC : W a ⊆ C := by
          intro w hw
          have hwComp : w ∈ connectedComponentIn U u :=
            (hWconn a).isPreconnected.subset_connectedComponentIn huW (hWsub a) hw
          have hCu : C = connectedComponentIn U u := connectedComponentIn_eq huC
          rw [hCu]
          exact hwComp
        have hpC : p a ∈ C := hWtoC (hp a)
        have hEq : C = rep a := by
          exact connectedComponentIn_eq hpC
        exact ⟨a, haI, hEq⟩
      have hrepFinite : (rep '' (I : Set A)).Finite := I.finite_toSet.image rep
      have hcomponentsSubset : components ⊆ rep '' (I : Set A) := by
        intro C hC
        rcases hC with ⟨x, hx, rfl⟩
        obtain ⟨a, haI, hEq⟩ := hrepresent x hx
        exact (Set.mem_image rep (I : Set A) (connectedComponentIn U x)).2
          ⟨a, haI, hEq.symm⟩
      refine ⟨hrepFinite.subset hcomponentsSubset, ?_⟩
      intro x hx y hy hne
      let C : Set E := connectedComponentIn U x
      let D : Set E := connectedComponentIn U y
      apply Set.disjoint_left.mpr
      intro z hzc hzd
      by_cases hzU : z ∈ U
      · let Ecomp : Set E := connectedComponentIn U z
        have hEopen : IsOpen Ecomp := hUopen.connectedComponentIn
        have hzE : z ∈ Ecomp := mem_connectedComponentIn hzU
        obtain ⟨a, haE, haC⟩ := mem_closure_iff.mp hzc Ecomp hEopen hzE
        obtain ⟨b, hbE, hbD⟩ := mem_closure_iff.mp hzd Ecomp hEopen hzE
        have hCa : C = connectedComponentIn U a := connectedComponentIn_eq haC
        have hza : Ecomp = connectedComponentIn U a := connectedComponentIn_eq haE
        have hDb : D = connectedComponentIn U b := connectedComponentIn_eq hbD
        have hzb : Ecomp = connectedComponentIn U b := connectedComponentIn_eq hbE
        have hCE : C = Ecomp := hCa.trans hza.symm
        have hDE : D = Ecomp := hDb.trans hzb.symm
        exact hne (hCE.trans hDE.symm)
      · have hzclU : z ∈ closure U := closure_mono (connectedComponentIn_subset U x) hzc
        have hzA : z ∈ A := by
          change z ∈ frontier U
          rw [hUopen.frontier_eq]
          exact ⟨hzclU, hzU⟩
        obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hlocal⟩ := hΩ_lipschitz z hzA
        obtain ⟨Wz, δz, _hWzopen, hWzconn, hWzsub, hδz, hlocz⟩ :=
          exists_connected_lipschitz_chart z Q hr hφ0 hφ hlocal
        have hzball : z ∈ Metric.ball z δz := Metric.mem_ball_self hδz
        obtain ⟨a, haBall, haC⟩ :=
          mem_closure_iff.mp hzc (Metric.ball z δz) Metric.isOpen_ball hzball
        obtain ⟨b, hbBall, hbD⟩ :=
          mem_closure_iff.mp hzd (Metric.ball z δz) Metric.isOpen_ball hzball
        have haU : a ∈ U := connectedComponentIn_subset U x haC
        have hbU : b ∈ U := connectedComponentIn_subset U y hbD
        have haW : a ∈ Wz := hlocz a haU haBall
        have hbW : b ∈ Wz := hlocz b hbU hbBall
        have hWtoC : Wz ⊆ C := by
          intro w hw
          have hwComp : w ∈ connectedComponentIn U a :=
            hWzconn.isPreconnected.subset_connectedComponentIn haW hWzsub hw
          have hCa : C = connectedComponentIn U a := connectedComponentIn_eq haC
          rw [hCa]
          exact hwComp
        have hWtoD : Wz ⊆ D := by
          intro w hw
          have hwComp : w ∈ connectedComponentIn U b :=
            hWzconn.isPreconnected.subset_connectedComponentIn hbW hWzsub hw
          have hDb : D = connectedComponentIn U b := connectedComponentIn_eq hbD
          rw [hDb]
          exact hwComp
        obtain ⟨w, hw⟩ := hWzconn.nonempty
        have hwC : w ∈ C := hWtoC hw
        have hwD : w ∈ D := hWtoD hw
        have hCw : C = connectedComponentIn U w := connectedComponentIn_eq hwC
        have hDw : D = connectedComponentIn U w := connectedComponentIn_eq hwD
        exact hne (hCw.trans hDw.symm)

end PaperFormalization.Internal

end
