module

public import PaperFormalization.Internal.Section8ThickHarmonic
public import PaperFormalization.Internal.Section5ThickPatch
public import PaperFormalization.Internal.Section2SepHolderPoint

/-! # Section 8 thick gap: the far-regime derivative bound (variable bonding)

Variable analogue of `section5_thick_far_bound`: the interior estimate on `B(x, 2ρ) ⊆ U` bounds the derivative of any `C¹`
representative of `u₊` at `x` by `C_V ‖φ‖∞`. The harmonicity is `section8_thick_harmonic` and the
`L∞` bound `‖u₊‖∞ ≤ ‖φ‖∞` on `U` is an explicit hypothesis (the `L∞` statement of the contract). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section RobinVar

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

/-- Far regime for a variable Robin solution: the interior estimate on `B(x, 2ρ) ⊆ U`, harmonicity from
`section8_thick_harmonic`, `L∞` bound from the hypothesis `hlinf`. -/
theorem section8_thick_far_bound
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hlinf : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
        (volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))))
    (β : ℝ≥0) (ρ CV : ℝ) (hρ : 0 < ρ) (hCV : 0 < CV) (hV : section2SepV12Prop n β ρ CV)
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (w : 𝔼 n → ℝ)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (x : 𝔼 n)
    (hxU : Metric.ball x (2 * ρ) ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :
    ‖fderiv ℝ w x‖ ≤ CV * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hsub : Metric.ball x (2 * ρ) ⊆ ((⟨_, hUo⟩ : 𝒪 n) : Set (𝔼 n)) ∩ Metric.ball x (2 * ρ) :=
    Set.subset_inter hxU le_rfl
  have hVx := hV ⟨_, hUo⟩ ⟨u.val.fst, u.property.1⟩ (fun _ => 0) x x (2 * ρ) hsub
    (fun ψ hψ hψc hψs => section8_thick_harmonic hsol x (2 * ρ) hxU ψ hψ hψc hψs)
  have hle : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
      (volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball x (2 * ρ))) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans hlinf
  refine section5_thick_deriv_of_patch β _ (Metric.ball x ρ) Metric.isOpen_ball
    ((Metric.ball_subset_ball (by linarith)).trans hxU) _ w hwC hwae CV hCV.le _ hfin ?_ x
    (Metric.mem_ball_self hρ)
  obtain ⟨wx, hwxd, hwxC, hwxae, hwxb⟩ := hVx
  exact ⟨wx, hwxd, hwxC, hwxae, hwxb.trans (mul_le_mul' le_rfl hle)⟩

end RobinVar

end PaperFormalization.Internal

end
