module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Internal.Section2SepHolderPoint
public import PaperFormalization.Internal.Section2SepHolderRobin
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section2TPOuter
public import PaperFormalization.Internal.Section2TPGlue
public import PaperFormalization.Internal.Section2TPPatch
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Preliminary regularity: the plus-phase bound for one extension `F` of the Dirichlet datum

With `‖F‖_{C¹,β} = N` finite and `‖φ‖∞ = Φ ≤ N`: the outer Dirichlet patches are bounded by
`C₁₁ (Φ + N) ≤ 2 C₁₁ N`, the interior-estimate balls by `C₁₂ Φ` (the L∞ bound), the local regularity set by its own bound; all are
`≤ K₀ κ N`, and the gluing of representatives at the scale `s₁/4` (`s₁ = r/(8(M+1))`) gives the bound on `U \ G`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- `sup_S |f| ≤ sup |F| ≤ ‖F‖_{C¹,β}` for a `C¹` function `F` equal to `f` on `S`. -/
theorem section2_tp_sup_le_ext {n : ℕ} (β : ℝ≥0) (S : Set (𝔼 n)) (f F : 𝔼 n → ℝ)
    (hF : ContDiff ℝ 1 F) (hFf : Set.EqOn F f S) :
    Section3.section3SupNorm S f ≤
      section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ := by
  have h1 : Section3.section3SupNorm S f ≤ Section3.section3SupNorm Set.univ F := by
    unfold Section3.section3SupNorm
    refine iSup_le fun x => ?_
    rw [← hFf x.2]
    exact le_iSup (fun y : (Set.univ : Set (𝔼 n)) => ENNReal.ofReal ‖F y‖) ⟨x.1, trivial⟩
  refine h1.trans ?_
  rw [section2C1BetaNorm]
  exact le_self_add.trans le_self_add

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

/-- The plus-phase bound on `U \ G` for one extension `F` with `‖F‖_{C¹,β} = N`. -/
theorem section2_tp_plus_fixed
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (β : ℝ≥0) (hβ0 : 0 < β) (r M C₁₁ C₁₂ K₀ κ Φ N : ℝ) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hM : 0 < M) (hC₁₁0 : 0 ≤ C₁₁) (hC₁₂0 : 0 ≤ C₁₂) (hC₁₁ : 2 * C₁₁ ≤ K₀) (hC₁₂ : C₁₂ ≤ K₀)
    (hκ : 1 ≤ κ) (hΦ0 : 0 ≤ Φ) (hΦN : Φ ≤ N)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (hV : section2TPV11Prop n hn β r M C₁₁) (hI : section2SepV12Prop n β (r / (8 * (M + 1)) / 4) C₁₂)
    (hch : section2_c1beta_boundary_character β r M Ω) (ρ : ℝ) (hρ : 1 < ρ)
    (hcl : ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (f F : 𝔼 n → ℝ) (hF : ContDiff ℝ 1 F) (hFf : Set.EqOn F f (frontier (Ω : Set (𝔼 n))))
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))] (φ : 𝔼 n → ℝ))
    (hN : section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ =
      ENNReal.ofReal N)
    (G STL : Set (𝔼 n))
    (hSTL : ∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) \ G,
      Metric.infDist y ((D 0 : Set (𝔼 n)) ∪ D 1) < 1 / 4 → y ∈ STL)
    (w : 𝔼 n → ℝ)
    (hw : ∀ x ∈ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1), DifferentiableAt ℝ w x)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (hTL : (∀ z ∈ STL, |w z| ≤ K₀ * κ * N) ∧ (∀ z ∈ STL, ‖fderiv ℝ w z‖ ≤ K₀ * κ * N) ∧
      ∀ z ∈ STL, ∀ z' ∈ STL,
        ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ K₀ * κ * N * dist z z' ^ (β : ℝ)) :
    section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) \ G)
        ⟨w, fun x hx => hw x hx.1⟩ ≤
      ENNReal.ofReal ((3 + 2 / (r / (8 * (M + 1)) / 4) ^ (β : ℝ)) * (K₀ * κ * N)) := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hs₁ : 0 < r / (8 * (M + 1)) := by positivity
  have hs₁8 : r / (8 * (M + 1)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hN0 : 0 ≤ N := hΦ0.trans hΦN
  have hK0 : 0 ≤ K₀ := hC₁₂0.trans hC₁₂
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hK : 0 ≤ K₀ * κ * N := by positivity
  have hKN : K₀ * N ≤ K₀ * κ * N := by
    have := mul_le_mul_of_nonneg_left hκ (mul_nonneg hK0 hN0)
    linarith
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
    hΩc hDc γ hγ k hk φ u hsol
  have hu : ∀ T : Set (𝔼 n), T ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) →
      eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict T) ≤ ENNReal.ofReal Φ :=
    fun T hT => ((eLpNorm_mono_measure _ (Measure.restrict_mono hT le_rfl)).trans
      hlinf.1).trans hΦ.le
  have hNF : section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ < ⊤ := by
    rw [hN]
    exact ENNReal.ofReal_lt_top
  refine section2_tp_glue β hβ0 _ w _ _ _ (by positivity) hK
    (section2_tp_patch β Ω ((D 0 : Set (𝔼 n)) ∪ D 1) G STL Ω.isOpen _ w hwC hwae
      (r / (8 * (M + 1))) (K₀ * κ * N) hs₁ hs₁8 hK hSTL hTL ?_ ?_)
  · intro a ha
    have h := section2_tp_outer_patch hsol β r M C₁₁ hr4 hV hch ρ hρ hcl f F hF hFf hf hNF a ha
    obtain ⟨v, hv, hvC, hvae, hvb⟩ := h
    refine ⟨v, hv, hvC, hvae, hvb.trans ?_⟩
    rw [hN]
    have h1 : C₁₁ * (Φ + N) ≤ C₁₁ * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hC₁₁0
    have h2 : 2 * C₁₁ * N ≤ K₀ * N := mul_le_mul_of_nonneg_right hC₁₁ hN0
    calc _ ≤ ENNReal.ofReal C₁₁ * (ENNReal.ofReal Φ + ENNReal.ofReal N) :=
          mul_le_mul' le_rfl (add_le_add (hu _ Set.inter_subset_left) le_rfl)
      _ = ENNReal.ofReal (C₁₁ * (Φ + N)) := by
          rw [← ENNReal.ofReal_add hΦ0 hN0, ← ENNReal.ofReal_mul hC₁₁0]
      _ ≤ ENNReal.ofReal (K₀ * κ * N) := ENNReal.ofReal_le_ofReal (by linarith)
  · intro x hsub
    have h := hI ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1), hUo⟩
      ⟨u.val.fst, u.property.1⟩ (fun _ => 0) x x (2 * (r / (8 * (M + 1)) / 4))
      (Set.subset_inter hsub le_rfl)
      (fun ψ hψ hψc hψs => section2_sep_holder_harmonic hsol x _ hsub ψ hψ hψc hψs)
    obtain ⟨v, hv, hvC, hvae, hvb⟩ := h
    refine ⟨v, hv, hvC, hvae, hvb.trans ?_⟩
    have h1 : C₁₂ * Φ ≤ K₀ * N := mul_le_mul hC₁₂ hΦN hΦ0 hK0
    calc _ ≤ ENNReal.ofReal C₁₂ * ENNReal.ofReal Φ :=
          mul_le_mul' le_rfl (hu _ Set.inter_subset_left)
      _ = ENNReal.ofReal (C₁₂ * Φ) := (ENNReal.ofReal_mul hC₁₂0).symm
      _ ≤ ENNReal.ofReal (K₀ * κ * N) := ENNReal.ofReal_le_ofReal (by linarith)

end RobinTP

end PaperFormalization.Internal

end
