module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Internal.Section2NormExtension
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Internal.GT836ConormalCoverGlue
public import PaperFormalization.Internal.Section2TPOuter
public import PaperFormalization.Internal.Section2TPGlue
public import PaperFormalization.Internal.Section2TPPlusFixed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The plus-phase bound against the boundary `C¹,β` norm

`‖φ‖∞ ≤ sup_{∂Ω} |f| ≤ ‖f‖_{C¹,β(∂Ω)} < ∞`; the local bound `C_TL κ ‖φ‖∞` on `S_TL` becomes
pointwise; for every `C¹` extension `F` of `f` the fixed-extension bound holds with `N = ‖F‖_{C¹,β}`
(or trivially if `N = ∞`); the infimum passage (`section2_extension_infimum_passage`) replaces `N` by
`‖f‖_{C¹,β(∂Ω)}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section RobinTP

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

/-- The plus-phase bound on `U \ G` from the local bound on `S_TL`, the outer Dirichlet estimate and the interior estimate. -/
theorem section2_tp_plus
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (hβ0 : 0 < β) (r M C₁₁ C₁₂ CTL κ : ℝ) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hM : 0 < M) (hC₁₁0 : 0 ≤ C₁₁) (hC₁₂0 : 0 ≤ C₁₂) (hCTL : 0 < CTL) (hκ : 1 ≤ κ)
    (hV : section2TPV11Prop n hn β r M C₁₁) (hI : section2SepV12Prop n β (r / (8 * (M + 1)) / 4) C₁₂)
    (hch : section2_c1beta_boundary_character β r M Ω) (ρ : ℝ) (hρ : 1 < ρ)
    (hcl : ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (f : 𝔼 n → ℝ)
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))] (φ : 𝔼 n → ℝ))
    (hfβ : section2BoundaryC1BetaNorm β (frontier (Ω : Set (𝔼 n))) f < ⊤)
    (G STL : Set (𝔼 n))
    (hSTL : ∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) \ G,
      Metric.infDist y ((D 0 : Set (𝔼 n)) ∪ D 1) < 1 / 4 → y ∈ STL)
    (w : 𝔼 n → ℝ)
    (hw : ∀ x ∈ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1), DifferentiableAt ℝ w x)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (hwSTL : ∀ x ∈ STL, DifferentiableAt ℝ w x)
    (hTL : section2C1BetaNorm β STL ⟨w, hwSTL⟩ ≤ ENNReal.ofReal (CTL * κ) *
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n))))) :
    section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) \ G)
        ⟨w, fun x hx => hw x hx.1⟩ ≤
      ENNReal.ofReal ((3 + 2 / (r / (8 * (M + 1)) / 4) ^ (β : ℝ)) *
        max CTL (max (2 * C₁₁) C₁₂) * κ) *
        section2BoundaryC1BetaNorm β (frontier (Ω : Set (𝔼 n))) f := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hK1 : CTL ≤ max CTL (max (2 * C₁₁) C₁₂) := le_max_left _ _
  have hK2 : 2 * C₁₁ ≤ max CTL (max (2 * C₁₁) C₁₂) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : C₁₂ ≤ max CTL (max (2 * C₁₁) C₁₂) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ max CTL (max (2 * C₁₁) C₁₂) := hCTL.le.trans hK1
  have hc3 : 0 < 3 + 2 / (r / (8 * (M + 1)) / 4) ^ (β : ℝ) := by positivity
  have hB4 := section5_ess_sup_le_sup n Ω φ f hf
  have hsup := (section2_extension_continuity_sup n β (frontier (Ω : Set (𝔼 n))) f hfβ).2
  have hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤ := ((hB4.trans hsup).trans_lt hfβ).ne
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal = Φ := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦdef ▸ ENNReal.toReal_nonneg
  have hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := by
    rw [← hΦdef, ENNReal.ofReal_toReal hfin]
  have hTLr : section2C1BetaNorm β STL ⟨w, hwSTL⟩ ≤ ENNReal.ofReal (CTL * κ * Φ) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hCTL.le hκ0), ← hΦ]
    exact hTL
  have hTLb := gt836_v10_norm_le_bounds (by positivity) hTLr
  apply section2_extension_infimum_passage n β (frontier (Ω : Set (𝔼 n))) f _ _
    ENNReal.ofReal_lt_top hfβ
  intro F hF hFf
  have hCk : 0 < (3 + 2 / (r / (8 * (M + 1)) / 4) ^ (β : ℝ)) *
      max CTL (max (2 * C₁₁) C₁₂) * κ := by
    have h1 : 0 < max CTL (max (2 * C₁₁) C₁₂) := hCTL.trans_le hK1
    have h2 : 0 < κ := zero_lt_one.trans_le hκ
    positivity
  by_cases hNF : section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ = ⊤
  · rw [hNF, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCk).ne']
    exact le_top
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ,
      (section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩).toReal = N :=
    ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hNdef ▸ ENNReal.toReal_nonneg
  have hN : section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ =
      ENNReal.ofReal N := by
    rw [← hNdef, ENNReal.ofReal_toReal hNF]
  have hΦN : Φ ≤ N := by
    have h1 : ENNReal.ofReal Φ ≤ ENNReal.ofReal N := by
      rw [← hΦ, ← hN]
      exact hB4.trans (section2_tp_sup_le_ext β _ f F hF hFf)
    exact (ENNReal.ofReal_le_ofReal_iff hN0).1 h1
  have hTLK : CTL * κ * Φ ≤ max CTL (max (2 * C₁₁) C₁₂) * κ * N :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK1 hκ0) hΦN hΦ0 (mul_nonneg hK0 hκ0)
  have hfix := section2_tp_plus_fixed hsol hΩc hDc β hβ0 r M C₁₁ C₁₂
    (max CTL (max (2 * C₁₁) C₁₂)) κ Φ N hr hr4 hM hC₁₁0 hC₁₂0 hK2 hK3 hκ hΦ0 hΦN hΦ hV hI hch
    ρ hρ hcl f F hF hFf hf hN G STL hSTL w hw hwC hwae
    (section2_tp_bounds_mono β STL w hTLK hTLb)
  refine hfix.trans (le_of_eq ?_)
  rw [hN, ← ENNReal.ofReal_mul hCk.le]
  congr 1
  ring

end RobinTP

end PaperFormalization.Internal

end
