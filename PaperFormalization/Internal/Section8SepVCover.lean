module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperFormalization.Internal.Section8SepVNear
import PaperFormalization.Internal.Section8SepVAux
import PaperFormalization.Internal.Section8Sep0Harmonic
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2SepHolderRobin
import Mathlib.Tactic.Linarith

/-! # Separated estimate, variable `γ`: the patch cover of `U ∩ B(x₀, r)`

A boundary patch (`section8_sepv_near`, the separated Hölder estimate at radius `r/2` for the Hölder trace) at a frontier
point `ρ/2`-close to `x`, an interior ball `B(x, ρ/8)` otherwise; `ρ = rc / (8 (M + 1))`; bound
`K (1 + 1/kᵢ) Φ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section Robin

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : Fin 2 → 𝔼 n → ℝ} {hγ : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), 0 < γ i x}
  {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- The patches of the separated-estimate core: every point `x ∈ U ∩ B(x₀, r)` has an open patch containing the
points of `U ∩ B(x₀, r)` at distance `< ρ/8`, with a `C¹` representative of `u₊` of
`section2C1BetaNorm ≤ K (1 + 1/kᵢ) Φ`: a boundary patch `U ∩ B(z, ρ)` (local conormal estimate) if `x` is `ρ/2`-close
to `Dᵢ` (separated Hölder estimate at `z` with radius `r/2` for the Hölder trace), an interior ball `B(x, ρ/8)` otherwise. -/
theorem section8_sepv_core_patch
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hT1 : section2SepRegLocalTraceProp) (hLINF : s8_linf_statement) (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀) (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγL : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), ∀ y ∈ frontier (D i : Set (𝔼 n)),
      |γ i x - γ i y| ≤ Λ * dist x y)
    (r rc M ρ : ℝ) (hr : 0 < r) (hrc : 0 < rc) (hrcr : rc ≤ r / 4) (hρ : 0 < ρ)
    (hρdef : ρ = rc / (8 * (M + 1))) (hρr : ρ ≤ r / 4)
    (C₀ CT CV C₂ K : ℝ) (hC₀ : 0 ≤ C₀) (hCT : 0 ≤ CT) (hCV : 0 ≤ CV) (hC₂ : 0 ≤ C₂)
    (h : ℝ) (hh : max Λ 0 * γ₀⁻¹ ^ 2 * (2 * rc) ^ (1 - (β : ℝ)) ≤ h)
    (hK1 : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT) + h * (C₀ + 1)) ≤ K) (hK2 : C₂ ≤ K)
    (hV : section2SepRegV10Prop n β rc M CV) (hI : section2SepV12Prop n β (ρ / 8) C₂)
    (i : Fin 2) (x₀ : 𝔼 n) (hball : Metric.ball x₀ (4 * r) ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball x₀ (4 * r)) (closure (D l : Set (𝔼 n))))
    (hchar : section2_c1beta_boundary_character β rc M (D i))
    (hS0 : ∀ (z : EuclideanSpace ℝ (Fin n)), z ∈ frontier (D i : Set (𝔼 n)) →
      Metric.ball z (4 * (r / 2)) ⊆ (Ω : Set (𝔼 n)) →
      (∀ l : Fin 2, l ≠ i →
        Disjoint (Metric.ball z (4 * (r / 2))) (closure (D l : Set (𝔼 n)))) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) ∧
        v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2))] (u.val.fst.fst : 𝔼 n → ℝ) ∧
        section3HolderNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball z (r / 2)) v ≤
          ENNReal.ofReal C₀ * eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))))
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (vm : 𝔼 n → ℝ)
    (hvmae : vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ))
    (hvmc : ContinuousOn vm (closure (D i : Set (𝔼 n))))
    (hvmH : section3HolderSeminorm β (D i : Set (𝔼 n)) vm ≤ ENNReal.ofReal (CT / k i * Φ)) :
    ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball x₀ r,
      ∃ (O : Set (𝔼 n)) (v : 𝔼 n → ℝ), IsOpen O ∧
        (∀ x' ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball x₀ r,
          dist x x' < ρ / 8 → x' ∈ O) ∧ ContDiffOn ℝ 1 v O ∧
        v =ᵐ[volume.restrict O] (u.val.fst.fst : 𝔼 n → ℝ) ∧
        ∃ hv : ∀ z ∈ O, DifferentiableAt ℝ v z,
          section2C1BetaNorm β O ⟨v, hv⟩ ≤ ENNReal.ofReal (K * (1 + 1 / k i) * Φ) := by
  have hki : 0 < k i := hk i
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hB₀ : 0 ≤ CT / k i * Φ := mul_nonneg (div_nonneg hCT hki.le) hΦ0
  intro x hx
  have hxr : dist x x₀ < r := hx.2
  by_cases hnear : ∃ p ∈ (D i : Set (𝔼 n)), dist x p < ρ / 2
  · obtain ⟨p, hp, hxp⟩ := hnear
    have hxD : x ∉ (D i : Set (𝔼 n)) := fun h => hx.1.2 (subset_closure (hDsub i h))
    obtain ⟨z, hz, hxz⟩ := section2_sep_holder_frontier_near _ (D i).isOpen hxD hp hxp
    have hzball : Metric.ball z (4 * (r / 2)) ⊆ Metric.ball x₀ (4 * r) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have h1 := dist_triangle y z x
      have h2 := dist_triangle y x x₀
      rw [dist_comm z x] at h1
      linarith
    have hR : Metric.ball z (r / 2) ⊆ Metric.ball z (4 * (r / 2)) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨v₀, -, hv₀ae, hv₀H⟩ := hS0 z hz (hzball.trans hball)
      (fun l hl => (hdisj l hl).mono_left hzball)
    obtain ⟨vz, hvz, hvzC, hvzae, hvzb⟩ := section8_sepv_near hsol hΩc hDc hT1 hLINF β hβ hβ1
      γ₀ Λ hγ₀ hγb hγL rc M CV hrc h hh hCV hV i z hz (r / 2) (by linarith) (by linarith)
      ((hR.trans hzball).trans hball)
      (fun l hl => (hdisj l hl).mono_left (hR.trans hzball)) hchar Φ hΦ0 hΦ (C₀ * Φ)
      (CT / k i * Φ) (mul_nonneg hC₀ hΦ0) hB₀ v₀ hv₀ae
      (hv₀H.trans_eq (section2_sep_reg_ofReal_mul hC₀ hΦ)) vm hvmae hvmc hvmH
    refine ⟨_, vz, hUo.inter Metric.isOpen_ball, ?_, hvzC, hvzae, hvz, hvzb.trans ?_⟩
    · intro x' hx' hxx'
      refine ⟨hx'.1, Metric.mem_ball.2 ?_⟩
      rw [← hρdef]
      have := dist_triangle x' x z
      rw [dist_comm x' x] at this
      linarith
    · exact ENNReal.ofReal_le_ofReal (section8_sepv_near_const hCV hC₀ hCT
        (inv_nonneg.2 hγ₀.le) hh0 hki hΦ0 hK1)
  · simp only [not_exists, not_and, not_lt] at hnear
    have hxb : Metric.ball x (ρ / 2) ⊆ Metric.ball x₀ (4 * r) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have := dist_triangle y x x₀
      linarith
    have hdi : Disjoint (Metric.ball x (ρ / 2)) (closure (D i : Set (𝔼 n))) := by
      refine Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyD => ?_)
        Metric.isOpen_ball
      have := hnear y hyD
      rw [Metric.mem_ball, dist_comm] at hy
      linarith
    have hU' : Metric.ball x (ρ / 2) ⊆
        (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) :=
      section2_sep_holder_ball_subset _ _ (fun l => (D l : Set (𝔼 n))) i (hxb.trans hball)
        (fun l hl => (hdisj l hl).mono_left hxb) hdi
    have hxU : Metric.ball x (2 * (ρ / 8)) ⊆
        ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball x (ρ / 2) := by
      intro y hy
      have hy' : y ∈ Metric.ball x (ρ / 2) := Metric.ball_subset_ball (by linarith) hy
      exact ⟨hU' hy', hy'⟩
    obtain ⟨vx, hvx, hvxC, hvxae, hvxb⟩ := hI
      ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1), hUo⟩ ⟨u.val.fst, u.property.1⟩
      (fun _ => 0) x x (ρ / 2) hxU
      (fun ψ hψ hψc hψs => section8_sep0_harmonic hsol x (ρ / 2) hU' ψ hψ hψc hψs)
    refine ⟨_, vx, Metric.isOpen_ball, ?_, hvxC, hvxae, hvx, hvxb.trans ?_⟩
    · intro x' _ hxx'
      exact Metric.mem_ball.2 (by rw [dist_comm]; exact hxx')
    · have hγc : ∀ j, ContinuousOn (γ j) (frontier (D j : Set (𝔼 n))) := fun j =>
        section8_sep0_continuousOn _ (γ j) Λ (hγL j)
      have hlinf := hLINF n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
      dsimp only at hlinf
      have hu : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict
          (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
            Metric.ball x (ρ / 2))) ≤ ENNReal.ofReal Φ :=
        ((eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
          hlinf.1).trans hΦ.le
      calc _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal Φ := mul_le_mul' le_rfl hu
        _ = ENNReal.ofReal (C₂ * Φ) := (ENNReal.ofReal_mul hC₂).symm
        _ ≤ ENNReal.ofReal (K * (1 + 1 / k i) * Φ) :=
          ENNReal.ofReal_le_ofReal (section2_sep_reg_far_const hK2 hC₂ hki hΦ0)

end Robin

end PaperFormalization.Internal

end
