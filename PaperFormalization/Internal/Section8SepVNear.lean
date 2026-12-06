module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperFormalization.Internal.Section8SepVPatch
import PaperFormalization.Internal.Section8Sep0Harmonic
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.GT836BundleG07Chart
import PaperFormalization.Internal.GT836BundleStatements
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.Section2PhaseGeometry

/-! # Separated estimate, variable `γ`: a boundary patch

The local conormal estimate at `a ∈ ∂Dᵢ` in the complement chart of `Dᵢ` with the flux data of
`section8_sepv_patch_data`: a `C¹` representative of `u₊` on `U ∩ B(a, rc/(8(M+1)))` with bound
`C_V (Φ + N)`. -/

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

/-- A boundary patch: the local conormal estimate at `a ∈ ∂Dᵢ` with the complement chart of `Dᵢ` and the flux data
of `section8_sepv_patch_data`. -/
theorem section8_sepv_near
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hT1 : section2SepRegLocalTraceProp) (hLINF : s8_linf_statement) (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀) (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγL : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), ∀ y ∈ frontier (D i : Set (𝔼 n)),
      |γ i x - γ i y| ≤ Λ * dist x y)
    (rc M CV : ℝ) (hrc : 0 < rc) (h : ℝ) (hh : max Λ 0 * γ₀⁻¹ ^ 2 * (2 * rc) ^ (1 - (β : ℝ)) ≤ h) (hCV : 0 ≤ CV) (hV : section2SepRegV10Prop n β rc M CV)
    (i : Fin 2) (a : 𝔼 n) (ha : a ∈ frontier (D i : Set (𝔼 n))) (R : ℝ) (hrcR : rc < R)
    (h2rc : 2 * rc ≤ R) (hball : Metric.ball a R ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball a R) (closure (D l : Set (𝔼 n))))
    (hchar : section2_c1beta_boundary_character β rc M (D i))
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (A B₀ : ℝ) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (v₀ : 𝔼 n → ℝ)
    (hv₀ae : v₀ =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R)] (u.val.fst.fst : 𝔼 n → ℝ))
    (hv₀H : section3HolderNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R) v₀ ≤ ENNReal.ofReal A)
    (vm : 𝔼 n → ℝ)
    (hvmae : vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ))
    (hvmc : ContinuousOn vm (closure (D i : Set (𝔼 n))))
    (hvmH : section3HolderSeminorm β (D i : Set (𝔼 n)) vm ≤ ENNReal.ofReal B₀) :
    ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (rc / (8 * (M + 1))), DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (rc / (8 * (M + 1)))) ∧
      v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (rc / (8 * (M + 1))))] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (rc / (8 * (M + 1)))) ⟨v, hv⟩ ≤
        ENNReal.ofReal (CV * (Φ + (γ₀⁻¹ * (A + Φ) + (γ₀⁻¹ * (A + B₀) + h * (A + Φ))))) := by
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  obtain ⟨q, hqc, hqN, hqid⟩ := section8_sepv_patch_data hsol hΩc hDc hT1 hLINF β hβ hβ1 γ₀ Λ hγ₀ hγb hγL h i a R rc hrc hh
    hrcR hball hdisj Φ hΦ0 hΦ A B₀ hA hB₀ v₀ hv₀ae hv₀H vm hvmae hvmc hvmH
  have h2ball : Metric.ball a (2 * rc) ⊆ Metric.ball a R := Metric.ball_subset_ball h2rc
  have hWD : (U : Set (𝔼 n)) ∩ Metric.ball a (2 * rc) =
      Metric.ball a (2 * rc) \ closure (D i : Set (𝔼 n)) :=
    section2_sep_holder_inter_ball _ _ (fun l => (D l : Set (𝔼 n))) i (h2ball.trans hball)
      (fun l hl => (hdisj l hl).mono_left h2ball)
  obtain ⟨Q, b, hb0, hbC, hbM, hgraph⟩ :=
    GT836Bundle.section2_complement_chart n β rc M (D i) U a hchar ha hWD
  have haU : a ∈ frontier (U : Set (𝔼 n)) :=
    section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap i ha
  have hγc : ∀ j, ContinuousOn (γ j) (frontier (D j : Set (𝔼 n))) := fun j =>
    section8_sep0_continuousOn _ (γ j) Λ (hγL j)
  have hlinf := hLINF n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := hV U g.1.1 g.1.2 a haU Q b hb0 hbC hbM hgraph
    ⟨u.val.fst, u.property.1⟩ q hqc (hqN.trans_lt ENNReal.ofReal_lt_top) hqid
  refine ⟨v, hv, hvC, hvae, hvb.trans ?_⟩
  have hu : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict
      (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a rc)) ≤
      ENNReal.ofReal Φ :=
    ((eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
      hlinf.1).trans hΦ.le
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hN0 : 0 ≤ γ₀⁻¹ * (A + Φ) + (γ₀⁻¹ * (A + B₀) + h * (A + Φ)) :=
    add_nonneg (mul_nonneg (inv_nonneg.2 hγ₀.le) (add_nonneg hA hΦ0))
      (add_nonneg (mul_nonneg (inv_nonneg.2 hγ₀.le) (add_nonneg hA hB₀))
        (mul_nonneg hh0 (add_nonneg hA hΦ0)))
  calc _ ≤ ENNReal.ofReal CV * (ENNReal.ofReal Φ +
        ENNReal.ofReal (γ₀⁻¹ * (A + Φ) + (γ₀⁻¹ * (A + B₀) + h * (A + Φ)))) := mul_le_mul' le_rfl (add_le_add hu hqN)
    _ = ENNReal.ofReal (CV * (Φ + (γ₀⁻¹ * (A + Φ) + (γ₀⁻¹ * (A + B₀) + h * (A + Φ))))) := by
        rw [← ENNReal.ofReal_add hΦ0 hN0, ← ENNReal.ofReal_mul hCV]


end Robin

end PaperFormalization.Internal

end
