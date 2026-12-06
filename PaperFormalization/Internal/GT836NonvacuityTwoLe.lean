module

public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.GTInteriorC1Alpha
public import PaperFormalization.Internal.GT836NonvacuityBasic
public import PaperFormalization.Internal.GT836NonvacuityGeometry
public import PaperFormalization.Internal.WeakGradientLinear
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_candidate_nonvacuity_two_le :
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let c0Norm := fun {n : ℕ} (S : Set (E n)) (α : NNReal) (f : E n → ℝ) =>
  (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm α (fun x : S => f x)
let c0Member := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
    (α : NNReal) (f : E n → ℝ) =>
  ContinuousOn f (closure (W : Set (E n))) ∧ c0Norm (W : Set (E n)) α f < ⊤
let jetNorm := fun {n : ℕ} (S : Set (E n)) (α : NNReal)
    (v : E n → ℝ) (D : E n → E n) =>
  (⨆ x : S, ENNReal.ofReal |v x|) +
    (⨆ i : Fin n, ⨆ x : S, ENNReal.ofReal |D x i|) +
    (⨆ i : Fin n, eHolderNorm α (fun x : S => D x i))
let dataNorm := fun {n : ℕ} (S : Set (E n)) (α : NNReal) (f : Fin n → E n → ℝ) =>
  let F : E n → E n := fun x => WithLp.toLp 2 (fun i => f i x)
  (⨆ x : S, ENNReal.ofReal ‖F x‖) + eHolderNorm α (fun x : S => F x)
let zeroOnT := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
    (T : Set (E n)) (u : E n → ℝ) =>
  let μ := MeasureTheory.volume.restrict (W : Set (E n))
  ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ∃ h : E n → E n,
      PaperFormalization.Sobolev.has_weak_gradient_on W (fun x => max (ε * u x) 0) h ∧
      MeasureTheory.MemLp (fun x => max (ε * u x) 0) 2 μ ∧ MeasureTheory.MemLp h 2 μ ∧
      ∃ (v : ℕ → E n → ℝ) (G : ℕ → E n → E n),
        (∀ k : ℕ,
          ContinuousOn (v k) (closure (W : Set (E n))) ∧
          ContinuousOn (G k) (closure (W : Set (E n))) ∧
          (∀ x ∈ (W : Set (E n)), HasFDerivAt (v k) (innerSL ℝ (G k x)) x) ∧
          IsCompact (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v k x ≠ 0}) ∧
          Disjoint (closure {x : E n | x ∈ closure (W : Set (E n)) ∧ v k x ≠ 0}) T ∧
          PaperFormalization.Sobolev.has_weak_gradient_on W (v k) (G k) ∧
          MeasureTheory.MemLp (v k) 2 μ ∧ MeasureTheory.MemLp (G k) 2 μ) ∧
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => v k x - max (ε * u x) 0) 2 μ)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun x => G k x - h x) 2 μ)
          Filter.atTop (nhds 0)
let n : ℕ := 2
let α : NNReal := 1 / 2
let lam : ℝ := 1
let K : ℝ := 1
let d' : ℝ := 1
let T : Set (E n) := ∅
let W : TopologicalSpace.Opens (E n) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
let S : Set (E n) := Metric.ball 0 1
let a : Fin n → Fin n → E n → ℝ := fun i j _ => if i = j then 1 else 0
let f : Fin n → E n → ℝ := fun _ _ => 0
let g : E n → ℝ := fun _ => 0
let Λ : ℝ := 2
let u : E n → ℝ := fun _ => 0
let Du : E n → E n := fun _ => 0
2 ≤ n ∧ 0 < α ∧ α < 1 ∧ 0 < lam ∧ 0 < K ∧ 0 < d' ∧
  IsConnected (W : Set (E n)) ∧
  Bornology.IsBounded (W : Set (E n)) ∧
  IsCompact (closure S) ∧
  closure S ⊆ (W : Set (E n)) ∪ T ∧
  (⨅ x : S, ⨅ y : ↥(frontier (W : Set (E n)) \ T), edist (x : E n) (y : E n)) =
    ENNReal.ofReal d' ∧
  T ⊆ frontier (W : Set (E n)) ∧
  (∀ x ∈ T, ∃ r : ℝ, 0 < r ∧
    Metric.ball x r ∩ frontier (W : Set (E n)) ⊆ T ∧
    ∃ (D : TopologicalSpace.Opens (E n)) (ψ χ : E n → E n) (j : Fin n),
      Set.BijOn ψ (Metric.ball x r) (D : Set (E n)) ∧
      (∀ y ∈ Metric.ball x r, χ (ψ y) = y) ∧
      (∀ z ∈ (D : Set (E n)), ψ (χ z) = z) ∧
      (∀ i : Fin n,
        PaperFormalization.Holder.gt_interior_c1_alpha
          ⟨Metric.ball x r, Metric.isOpen_ball⟩ α (fun y => ψ y i) ∧
        PaperFormalization.Holder.gt_interior_c1_alpha D α (fun z => χ z i)) ∧
      (∀ y ∈ Metric.ball x r ∩ (W : Set (E n)), 0 < ψ y j) ∧
      (∀ y ∈ Metric.ball x r ∩ frontier (W : Set (E n)), ψ y j = 0)) ∧
  (∀ i j : Fin n, c0Member W α (a i j)) ∧
  (∀ i : Fin n, c0Member W α (fun _ => (0 : ℝ))) ∧
  (∀ i : Fin n, MeasureTheory.MemLp (fun _ : E n => (0 : ℝ)) ⊤
    (MeasureTheory.volume.restrict (W : Set (E n)))) ∧
  MeasureTheory.MemLp (fun _ : E n => (0 : ℝ)) ⊤ (MeasureTheory.volume.restrict (W : Set (E n))) ∧
  MeasureTheory.MemLp g ⊤ (MeasureTheory.volume.restrict (W : Set (E n))) ∧
  (ContinuousOn (fun x : E n => WithLp.toLp 2 (fun i => f i x))
    (closure (W : Set (E n))) ∧ dataNorm (W : Set (E n)) α f < ⊤) ∧
  (∀ x ∈ (W : Set (E n)), ∀ ξ : E n,
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => a i j x * ξ i * ξ j))) ≥ lam * ‖ξ‖ ^ 2) ∧
  0 < Λ ∧
  (∀ x ∈ (W : Set (E n)),
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |a i j x| ^ 2))) ≤ Λ ^ 2 ∧
    lam ^ (-2 : ℤ) *
        (Finset.sum Finset.univ (fun _ : Fin n => (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2))) +
      lam ^ (-1 : ℤ) * |(0 : ℝ)| ≤ (0 : ℝ) ^ 2) ∧
  (max
    (max (⨆ i : Fin n, ⨆ j : Fin n, c0Norm (W : Set (E n)) α (a i j))
      (⨆ i : Fin n, c0Norm (W : Set (E n)) α (fun _ => (0 : ℝ))))
    (max (⨆ i : Fin n, ⨆ x : W, ENNReal.ofReal |(0 : ℝ)|)
      (⨆ x : W, ENNReal.ofReal |(0 : ℝ)|)) ≤ ENNReal.ofReal K) ∧
    PaperFormalization.Sobolev.has_weak_gradient_on W u Du ∧
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (W : Set (E n))) ∧
    MeasureTheory.MemLp Du 2 (MeasureTheory.volume.restrict (W : Set (E n))) ∧
    zeroOnT W T u ∧
    (∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (E n)) →
      MeasureTheory.integral (MeasureTheory.volume.restrict (W : Set (E n)))
        (fun x =>
          (Finset.sum Finset.univ (fun i : Fin n =>
            ((Finset.sum Finset.univ (fun j : Fin n => a i j x * Du x j)) +
              (0 : ℝ) * u x) * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))) -
          ((Finset.sum Finset.univ (fun i : Fin n => (0 : ℝ) * Du x i)) +
            (0 : ℝ) * u x) * ψ x) =
      MeasureTheory.integral (MeasureTheory.volume.restrict (W : Set (E n)))
        (fun x => (Finset.sum Finset.univ (fun i : Fin n =>
          f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))) - g x * ψ x))
 := by
  dsimp only
  have hholderOne :
      eHolderNorm (1 / 2 : ℝ≥0)
        (fun _ : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 => (1 : ℝ)) = 0 :=
    eHolderNorm_const (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) (1 / 2 : ℝ≥0) 1
  have hholderZero :
      eHolderNorm (1 / 2 : ℝ≥0)
        (fun _ : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 => (0 : ℝ)) = 0 :=
    eHolderNorm_const (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) (1 / 2 : ℝ≥0) 0
  have hcoeff (i j : Fin 2) :
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ENNReal.ofReal |(if i = j then 1 else 0 : ℝ)|) +
        eHolderNorm (1 / 2 : ℝ≥0)
          (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 =>
            if i = j then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      rw [hholderOne]
      have hsup : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ENNReal.ofReal |(1 : ℝ)|) ≤ (1 : ℝ≥0∞) :=
        iSup_le fun _ => by norm_num
      calc
        (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ENNReal.ofReal |(1 : ℝ)|) + 0 ≤ 1 + 0 := add_le_add hsup le_rfl
        _ = 1 := by simp
    · simp only [if_neg hij]
      rw [hholderZero]
      simp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Metric.isConnected_ball (by norm_num), Metric.isBounded_ball,
    Metric.isCompact_closure_ball, ?_, gt836_two_ball_frontier_distance,
    by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_,
    has_weak_gradient_on_zero (Ω :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, Metric.isOpen_ball⟩),
    MemLp.zero, MemLp.zero, ?_, ?_⟩
  · simpa using (Metric.closure_ball_subset_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).trans
        (Metric.closedBall_subset_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (ε₁ := 1) (ε₂ := 2) (by norm_num))
  · intro x hx
    simp at hx
  · intro i j
    refine ⟨continuousOn_const, ?_⟩
    exact lt_of_le_of_lt (hcoeff i j) (by simp)
  · intro i
    exact ⟨continuousOn_const, by simp⟩
  · intro i
    exact MemLp.zero
  · exact MemLp.zero
  · exact MemLp.zero
  · constructor
    · exact continuousOn_const
    · have hvec : (WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℝ)) :
          EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i
        simp
      simp [hvec]
  · intro x hx ξ
    simpa [gt836_identity_coefficient] using
      (gt836_identity_quadratic ξ).ge
  · intro x hx
    constructor
    · norm_num
    · norm_num
  · apply max_le
    · apply max_le
      · exact iSup_le fun i => iSup_le fun j => by
          simpa using hcoeff i j
      · let W₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
            ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
        have hholderZeroW :
            eHolderNorm (1 / 2 : ℝ≥0) (fun _ : W₂ => (0 : ℝ)) = 0 :=
          eHolderNorm_const W₂ (1 / 2 : ℝ≥0) 0
        change (⨆ i : Fin 2,
          (⨆ x : W₂, ENNReal.ofReal |(0 : ℝ)|) +
            eHolderNorm (1 / 2 : ℝ≥0) (fun _ : W₂ => (0 : ℝ))) ≤ ENNReal.ofReal 1
        rw [hholderZeroW]
        simp
    · apply max_le <;> simp
  · intro ε hε
    refine ⟨0, ?_, ?_, MemLp.zero, ?_⟩
    · have hzeroField : (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
        funext x
        rfl
      simpa [hzeroField] using (has_weak_gradient_on_zero (Ω :=
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, Metric.isOpen_ball⟩))
    · simpa using (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ))
        2 (MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)))
    · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
      constructor
      · intro k
        refine ⟨continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_, MemLp.zero, MemLp.zero⟩
        · intro x hx
          simpa using (hasFDerivAt_const (0 : ℝ) x)
        · simp
        · simp
        · simpa using (has_weak_gradient_on_zero (Ω :=
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, Metric.isOpen_ball⟩))
      · constructor
        · simpa using (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds (0 : ℝ≥0∞)))
        · simpa using (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds (0 : ℝ≥0∞)))
  · intro ψ hψ hcompact hsupport
    simp

end PaperFormalization.Internal

end
