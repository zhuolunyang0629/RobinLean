module

public import PaperFormalization.Internal.DongLiSuppliedH1
public import PaperFormalization.Internal.Section2RegMorrey
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
import PaperFormalization.Internal.Section2MatrixHolder
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2LinfBound
import Mathlib.Tactic.Linarith

/-! # Separated local Hölder estimate: a boundary patch at a frontier point of one placed inclusion

The matrix local Hölder estimate (`section2_matrix_local_holder`, conditional on the Dong–Li and Morrey estimates) applied to the plus phase with
`W = U`, the flux `q = -γ⁻¹(T₊u₊ - T₋u₋)` (`Kq = (2/γ)‖φ‖∞`) and `Ku = ‖φ‖∞` (the L∞ bound). The radius bound
`r₀` and the constant come from the matrix local Hölder estimate for the reference shape, before the Robin data; the property after
the constant is packaged as `section2SepPatchProp`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The boundary patch property at radius `t` with constant `C` for the reference shape `B` (the part of
`section2_sep_holder_patch` after its constants). -/
@[expose] def section2SepPatchProp (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (B : 𝒪 n) (t C : ℝ) : Prop :=
  ∀ (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n)
    (hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))) (hΩL : Geometry.has_lipschitz_boundary Ω)
    (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)) (hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
    (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
  IsConnected (Ω : Set (𝔼 n)) → (∀ i, IsConnected (D i : Set (𝔼 n))) →
  eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n)))) ≠ ⊤ →
  ∀ (i : Fin 2) (c z : 𝔼 n), (D i : Set (𝔼 n)) = (fun x => x + c) '' (B : Set (𝔼 n)) →
  z ∈ frontier (D i : Set (𝔼 n)) → Metric.ball z (4 * t) ⊆ (Ω : Set (𝔼 n)) →
  (∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z (4 * t)) (closure (D l : Set (𝔼 n)))) →
  ∃ v : 𝔼 n → ℝ,
    v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball z t)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
    ContinuousOn v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) ∧
    Section3.section3SupNorm
        (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) v +
      Section3.section3HolderSeminorm β
        (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) v ≤
      ENNReal.ofReal (C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal))

/-- The matrix local Hölder estimate at a boundary patch of one placed inclusion (constant before the Robin data). -/
theorem section2_sep_holder_patch (hE1 : dongli_thm26_identity_statement)
    (hE2 : section2_evans_morrey_statement)
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (B : 𝒪 n)
    (hBb : Bornology.IsBounded (B : Set (𝔼 n))) (hBc : IsConnected (B : Set (𝔼 n)))
    (hBβ : section2_has_c1beta_boundary β B) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ t : ℝ, 0 < t → t ≤ r₀ → ∃ C : ℝ, 0 < C ∧
      section2SepPatchProp n hn β B t C := by
  obtain ⟨r₀, hr₀, hMX⟩ := section2_matrix_local_holder hE1 hE2 n hn β hβ0 hβ1 B hBb hBc hBβ
  refine ⟨r₀, hr₀, fun t ht htr => ?_⟩
  obtain ⟨C, hC, hMXt⟩ := hMX t ht htr
  refine ⟨C, hC, ?_⟩
  intro Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u hsol hΩc hDc hfin i c z hpl hz hball hdisj
  have hΦ : 0 ≤ (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := ENNReal.toReal_nonneg
  obtain ⟨hqm, hqb, hid⟩ := section2_sep_holder_mx_inputs hsol hΩc hDc i z (4 * t) (3 * t)
    (by linarith) hball hdisj hfin _ hpl
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  have hWD : (U : Set (𝔼 n)) ∩ Metric.ball z (4 * t) =
      Metric.ball z (4 * t) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) := by
    rw [← hpl]
    exact section2_sep_holder_inter_ball _ _ (fun l => (D l : Set (𝔼 n))) i hball hdisj
  have hz' : z ∈ frontier ((fun x => x + c) '' (B : Set (𝔼 n))) := by rw [← hpl]; exact hz
  have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
    hΩc hDc γ hγ k hk φ u hsol
  have hKu : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((U : Set (𝔼 n)) ∩ Metric.ball z (4 * t))) ≤
      ENNReal.ofReal (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := by
    rw [ENNReal.ofReal_toReal hfin]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
      hlinf.1
  obtain ⟨v, hv1, hv2, hv3⟩ := hMXt c z U g.1.1 g.1.2 hz' hWD ⟨u.val.fst, u.property.1⟩ _ _ _
    hΦ (mul_nonneg (div_nonneg zero_le_two hγ.le) hΦ) hKu hqm hqb hid
  exact ⟨v, hv1, hv2.mono subset_closure, hv3⟩

end PaperFormalization.Internal

end
