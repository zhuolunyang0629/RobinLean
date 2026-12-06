module

public import PaperFormalization.Frozen.H1Membership
public import PaperFormalization.Frozen.GTInteriorC1Alpha
public import Mathlib.Topology.Connected.Basic

/-! GT (2001), Corollary 8.36, p. 212; b=c=d=0, nu=0;
principal coefficients, divergence data and boundary portion retained. -/

public section

namespace PaperFormalization.External

axiom GT836Variable :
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
∀ (n : ℕ), 2 ≤ n → ∀ (α : NNReal), 0 < α → α < 1 →
∀ (lam K d' : ℝ), 0 < lam → 0 < K → 0 < d' →
∀ T : Set (E n),
∃ C : ℝ, 0 < C ∧
∀ (W : TopologicalSpace.Opens (E n)) (S : Set (E n)),
  IsConnected (W : Set (E n)) →
  Bornology.IsBounded (W : Set (E n)) →
  IsCompact (closure S) →
  closure S ⊆ (W : Set (E n)) ∪ T →
  (⨅ x : S, ⨅ y : ↥(frontier (W : Set (E n)) \ T), edist (x : E n) (y : E n)) =
    ENNReal.ofReal d' →
  T ⊆ frontier (W : Set (E n)) →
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
      (∀ y ∈ Metric.ball x r ∩ frontier (W : Set (E n)), ψ y j = 0)) →
  ∀ (a : Fin n → Fin n → E n → ℝ) (f : Fin n → E n → ℝ) (g : E n → ℝ),
  (∀ i j : Fin n, c0Member W α (a i j)) →
  (∀ i : Fin n, c0Member W α (fun _ => (0 : ℝ))) →
  (∀ i : Fin n, MeasureTheory.MemLp (fun _ : E n => (0 : ℝ)) ⊤
    (MeasureTheory.volume.restrict (W : Set (E n)))) →
  MeasureTheory.MemLp (fun _ : E n => (0 : ℝ)) ⊤ (MeasureTheory.volume.restrict (W : Set (E n))) →
  MeasureTheory.MemLp g ⊤ (MeasureTheory.volume.restrict (W : Set (E n))) →
  (ContinuousOn (fun x : E n => WithLp.toLp 2 (fun i => f i x))
    (closure (W : Set (E n))) ∧ dataNorm (W : Set (E n)) α f < ⊤) →
  (∀ x ∈ (W : Set (E n)), ∀ ξ : E n,
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => a i j x * ξ i * ξ j))) ≥ lam * ‖ξ‖ ^ 2) →
  ∀ Λ : ℝ, 0 < Λ →
  (∀ x ∈ (W : Set (E n)),
    (Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n => |a i j x| ^ 2))) ≤ Λ ^ 2 ∧
    lam ^ (-2 : ℤ) *
        (Finset.sum Finset.univ (fun _ : Fin n => (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2))) +
      lam ^ (-1 : ℤ) * |(0 : ℝ)| ≤ (0 : ℝ) ^ 2) →
  (max
    (max (⨆ i : Fin n, ⨆ j : Fin n, c0Norm (W : Set (E n)) α (a i j))
      (⨆ i : Fin n, c0Norm (W : Set (E n)) α (fun _ => (0 : ℝ))))
    (max (⨆ i : Fin n, ⨆ x : W, ENNReal.ofReal |(0 : ℝ)|)
      (⨆ x : W, ENNReal.ofReal |(0 : ℝ)|)) ≤ ENNReal.ofReal K) →
  ∀ (u : E n → ℝ) (Du : E n → E n),
    PaperFormalization.Sobolev.has_weak_gradient_on W u Du →
    MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (W : Set (E n))) →
    MeasureTheory.MemLp Du 2 (MeasureTheory.volume.restrict (W : Set (E n))) →
    zeroOnT W T u →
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
          f i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ)))) - g x * ψ x)) →
    ∃ (v : E n → ℝ) (Dv : E n → E n),
      Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (W : Set (E n)))) v u ∧
      PaperFormalization.Holder.gt_interior_c1_alpha W α v ∧
      ContinuousOn v ((W : Set (E n)) ∪ T) ∧
      ContinuousOn Dv ((W : Set (E n)) ∪ T) ∧
      (∀ x ∈ (W : Set (E n)), HasFDerivAt v (innerSL ℝ (Dv x)) x) ∧
      (∀ S' : Set (E n), IsCompact S' → S' ⊆ (W : Set (E n)) ∪ T →
        jetNorm S' α v Dv < ⊤) ∧
      jetNorm S α v Dv ≤
        ENNReal.ofReal C * ((⨆ x : W, ENNReal.ofReal |u x|) +
          (⨆ x : W, ENNReal.ofReal |g x|) +
          dataNorm (W : Set (E n)) α f)

end PaperFormalization.External

end
