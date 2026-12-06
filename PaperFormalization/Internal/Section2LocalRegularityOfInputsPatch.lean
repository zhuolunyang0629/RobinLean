module

public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2RegRigidCalculusGeometry
import PaperFormalization.Internal.Section2LinfBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The patches of the local regularity assembly

Near an inclusion (threshold `infDist < r/2`, `r = min(r₁/16, ρ₀/8)`): separated regularity at a
frontier point; elsewhere in `Nδ` (collar clearance): the interior estimate on a ball inside `U`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section RobinTL

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : ℝ} {hγ : 0 < γ} {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- The local patches: every point of `S` (within `δ` of the inclusions, away from the gap
patch, hence `r₁`-far from one inclusion by fixed-family separation) has an open patch inside `U`
containing the points of `S` at distance `< r/8`: separated regularity at a frontier point `z`
(radius `r = min(r₁/16, ρ₀/8)`) if `x` is `r/2`-close to some `Dᵢ`, an interior ball `B(x, r/8)`
otherwise. -/
theorem section2_tl_patch
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (ρ₀ δ r r₁ : ℝ) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ) (hδρ : δ < ρ₀ / 2) (hr : 0 < r)
    (hr1 : r ≤ r₁ / 16) (hr2 : r ≤ ρ₀ / 8)
    (hclu : ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ₀ ≤ dist x y)
    (CS C₂ K : ℝ) (hCS : 0 ≤ CS) (hC₂ : 0 ≤ C₂) (hK1 : CS ≤ K) (hK2 : C₂ ≤ K)
    (hS : ∀ (i : Fin 2) (z : 𝔼 n), z ∈ frontier (D i : Set (𝔼 n)) →
      Metric.ball z (4 * r) ⊆ (Ω : Set (𝔼 n)) →
      (∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * r)) (closure (D l : Set (𝔼 n)))) →
      ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z r, DifferentiableAt ℝ v x),
        ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z r) ∧
        v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z r)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
        section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z r) ⟨v, hv⟩ ≤
          ENNReal.ofReal (CS * (1 + 1 / k i)) * eLpNorm φ ∞
            ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
              (frontier (Ω : Set (𝔼 n)))))
    (hI : section2SepV12Prop n β (r / 8) C₂)
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (S : Set (𝔼 n)) (hSU : S ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))
    (hSδ : ∀ x ∈ S, Metric.infDist x ((D 0 : Set (𝔼 n)) ∪ D 1) < δ)
    (hSG : ∀ x ∈ S, r₁ ≤ Metric.infDist x (D 0 : Set (𝔼 n)) ∨
      r₁ ≤ Metric.infDist x (D 1 : Set (𝔼 n))) :
    ∀ x ∈ S, ∃ (O : Set (𝔼 n)) (v : 𝔼 n → ℝ), IsOpen O ∧
      O ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) ∧
      (∀ x' ∈ S, dist x x' < r / 8 → x' ∈ O) ∧ ContDiffOn ℝ 1 v O ∧
      v =ᵐ[volume.restrict O] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      ∃ hv : ∀ z ∈ O, DifferentiableAt ℝ v z,
        section2C1BetaNorm β O ⟨v, hv⟩ ≤ ENNReal.ofReal (K * (1 + 1 / k 0 + 1 / k 1) * Φ) := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hk0 := hk 0
  have hk1 := hk 1
  have hκ : ∀ j : Fin 2, 1 + 1 / k j ≤ 1 + 1 / k 0 + 1 / k 1 :=
    Fin.forall_fin_two.2 ⟨by have := one_div_pos.2 hk1; linarith,
      by have := one_div_pos.2 hk0; linarith⟩
  intro x hx
  have hxU := hSU hx
  by_cases hnear : ∃ i : Fin 2, ∃ p ∈ (D i : Set (𝔼 n)), dist x p < r / 2
  · obtain ⟨i, p, hp, hxp⟩ := hnear
    have hki := hk i
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, r₁ ≤ Metric.infDist x (D j : Set (𝔼 n)) := by
      rcases hSG x hx with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    have hjne : j ≠ i := by
      rintro rfl
      have := (Metric.infDist_le_dist_of_mem hp).trans_lt hxp
      linarith
    have hfarl : ∀ l : Fin 2, l ≠ i → ∀ y ∈ (D l : Set (𝔼 n)), r₁ ≤ dist x y := by
      intro l hl y hy
      have hlj := section2_tl_fin_two hl hjne
      subst hlj
      exact hj.trans (Metric.infDist_le_dist_of_mem hy)
    have hxD : x ∉ (D i : Set (𝔼 n)) := fun hxi => hxU.2 (subset_closure (hDsub i hxi))
    obtain ⟨z, hz, hxz⟩ := section2_sep_holder_frontier_near _ (D i).isOpen hxD hp hxp
    obtain ⟨hzΩ, hzd⟩ := section2_tl_mem_of_closure (Ω : Set (𝔼 n)) Ω.isOpen (D i) (hDin i) ρ₀
      hρ₀ (fun x' hx' y hy => hclu x' (hDsub i hx') y hy) z (frontier_subset_closure hz)
    have hball : Metric.ball z (4 * r) ⊆ (Ω : Set (𝔼 n)) :=
      section2_tl_ball_subset _ Ω.isOpen z hzΩ (4 * r) (by positivity)
        (fun y hy => by have := hzd y hy; linarith)
    have hdisj : ∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * r)) (closure (D l : Set (𝔼 n))) := by
      intro l hl
      refine Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyl => ?_) Metric.isOpen_ball
      have h1 := hfarl l hl y hyl
      have h2 := dist_triangle x z y
      rw [Metric.mem_ball, dist_comm] at hy
      linarith
    obtain ⟨vz, hvz, hvzC, hvzae, hvzb⟩ := hS i z hz hball hdisj
    refine ⟨_, vz, hUo.inter Metric.isOpen_ball, Set.inter_subset_left, ?_, hvzC, hvzae, hvz,
      hvzb.trans ?_⟩
    · intro x' hx' hxx'
      refine ⟨hSU hx', Metric.mem_ball.2 ?_⟩
      have := dist_triangle x' x z
      rw [dist_comm x' x] at this
      linarith
    · have hCSk : 0 ≤ CS * (1 + 1 / k i) := by positivity
      rw [hΦ, ← ENNReal.ofReal_mul hCSk]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul hK1 (hκ i) (by positivity) (hCS.trans hK1)) hΦ0)
  · simp only [not_exists, not_and, not_lt] at hnear
    have hne : ((D 0 : Set (𝔼 n)) ∪ D 1).Nonempty :=
      (hDc 0).nonempty.mono Set.subset_union_left
    have hfr : ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ₀ - δ < dist x y :=
      section2_collar_clearance n Ω D ρ₀ δ hδ (by linarith) hclu hne x (hSδ x hx)
    have hballΩ : Metric.ball x (r / 2) ⊆ (Ω : Set (𝔼 n)) :=
      section2_tl_ball_subset _ Ω.isOpen x hxU.1 (r / 2) (by positivity)
        (fun y hy => by have := hfr y hy; linarith)
    have hdD : Disjoint (Metric.ball x (r / 2)) (closure ((D 0 : Set (𝔼 n)) ∪ D 1)) := by
      refine Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyD => ?_) Metric.isOpen_ball
      rw [Metric.mem_ball, dist_comm] at hy
      rcases hyD with hy0 | hy1
      · have := hnear 0 y hy0
        linarith
      · have := hnear 1 y hy1
        linarith
    have hU' : Metric.ball x (r / 2) ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) :=
      fun y hy => ⟨hballΩ hy, Set.disjoint_left.1 hdD hy⟩
    have hxU2 : Metric.ball x (2 * (r / 8)) ⊆
        ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball x (r / 2) := by
      intro y hy
      have hy' : y ∈ Metric.ball x (r / 2) := Metric.ball_subset_ball (by linarith) hy
      exact ⟨hU' hy', hy'⟩
    obtain ⟨vx, hvx, hvxC, hvxae, hvxb⟩ := hI
      ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1), hUo⟩ ⟨u.val.fst, u.property.1⟩
      (fun _ => 0) x x (r / 2) hxU2
      (fun ψ hψ hψc hψs => section2_sep_holder_harmonic hsol x (r / 2) hU' ψ hψ hψc hψs)
    refine ⟨_, vx, Metric.isOpen_ball, (Metric.ball_subset_ball (by linarith)).trans hU', ?_,
      hvxC, hvxae, hvx, hvxb.trans ?_⟩
    · intro x' _ hxx'
      exact Metric.mem_ball.2 (by rw [dist_comm]; exact hxx')
    · have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
        hΩc hDc γ hγ k hk φ u hsol
      have hu : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict
          (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
            Metric.ball x (r / 2))) ≤ ENNReal.ofReal Φ :=
        ((eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
          hlinf.1).trans hΦ.le
      have hKk : C₂ ≤ K * (1 + 1 / k 0 + 1 / k 1) := by
        have h01 : 1 ≤ 1 + 1 / k 0 + 1 / k 1 := by
          have := one_div_pos.2 hk0
          have := one_div_pos.2 hk1
          linarith
        exact hK2.trans (le_mul_of_one_le_right (hC₂.trans hK2) h01)
      calc _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal Φ := mul_le_mul' le_rfl hu
        _ = ENNReal.ofReal (C₂ * Φ) := (ENNReal.ofReal_mul hC₂).symm
        _ ≤ ENNReal.ofReal (K * (1 + 1 / k 0 + 1 / k 1) * Φ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKk hΦ0)

end RobinTL

end PaperFormalization.Internal

end
