module

public import PaperFormalization.Internal.Section8Sep0Patch
public import PaperFormalization.Internal.Section8Sep0Harmonic
import PaperFormalization.Internal.Section2MatrixHolder
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2SepHolderTransfer
import Mathlib.Tactic.Linarith

/-! # Separated Hölder estimate, variable `γ`: the patch theorem and the near estimate

Variable-`γ` copies of `section2_sep_holder_patch` and `section2_sep_holder_near`: the Robin flux bound
uses `γ₀` (`2/γ₀`) in place of `2/γ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The boundary-patch property at a boundary patch of one placed inclusion (constant before the Robin data), variable `γ`. -/
theorem section8_sep0_patch (hE1 : dongli_thm26_identity_statement)
    (hE2 : section2_evans_morrey_statement)
    (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (B : 𝒪 n)
    (hBb : Bornology.IsBounded (B : Set (𝔼 n))) (hBc : IsConnected (B : Set (𝔼 n)))
    (hBβ : section2_has_c1beta_boundary β B) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ t : ℝ, 0 < t → t ≤ r₀ → ∃ C : ℝ, 0 < C ∧
      section8Sep0PatchProp n hn β B t C := by
  obtain ⟨r₀, hr₀, hMX⟩ := section2_matrix_local_holder hE1 hE2 n hn β hβ0 hβ1 B hBb hBc hBβ
  refine ⟨r₀, hr₀, fun t ht htr => ?_⟩
  obtain ⟨C, hC, hMXt⟩ := hMX t ht htr
  refine ⟨C, hC, ?_⟩
  intro hLINF Ω D hΩb hΩL hDL hDin hclear hgap γ₀ hγ₀ γ hγ hγb hγc k hk φ u hsol hΩc hDc hfin
    i c z hpl hz hball hdisj
  have hΦ : 0 ≤ (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := ENNReal.toReal_nonneg
  have hlinf := hLINF n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  obtain ⟨hqm, hqb, hid⟩ := section8_sep0_mx_inputs hsol hlinf γ₀ hγ₀ hγb hγc i z (4 * t) (3 * t)
    (by linarith) hball hdisj hfin _ hpl
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  have hWD : (U : Set (𝔼 n)) ∩ Metric.ball z (4 * t) =
      Metric.ball z (4 * t) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) := by
    rw [← hpl]
    exact section2_sep_holder_inter_ball _ _ (fun l => (D l : Set (𝔼 n))) i hball hdisj
  have hz' : z ∈ frontier ((fun x => x + c) '' (B : Set (𝔼 n))) := by rw [← hpl]; exact hz
  have hKu : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((U : Set (𝔼 n)) ∩ Metric.ball z (4 * t))) ≤
      ENNReal.ofReal (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal := by
    rw [ENNReal.ofReal_toReal hfin]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
      hlinf.1
  obtain ⟨v, hv1, hv2, hv3⟩ := hMXt c z U g.1.1 g.1.2 hz' hWD ⟨u.val.fst, u.property.1⟩ _ _ _
    hΦ (mul_nonneg (div_nonneg zero_le_two hγ₀.le) hΦ) hKu hqm hqb hid
  exact ⟨v, hv1, hv2.mono subset_closure, hv3⟩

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

/-- Near an inclusion: a boundary patch at a frontier point bounds any `C¹` representative there. -/
theorem section8_sep0_near
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hLINF : s8_linf_statement)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγc : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (𝔼 n))))
    (β : ℝ≥0) (B : 𝒪 n) (i : Fin 2) (c : 𝔼 n)
    (hpl : (D i : Set (𝔼 n)) = (fun x => x + c) '' (B : Set (𝔼 n))) (t C : ℝ) (hC : 0 < C)
    (hP : section8Sep0PatchProp n hn β B t C)
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (w : 𝔼 n → ℝ)
    (hwC : ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
    (hwae : w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (z : 𝔼 n) (hz : z ∈ frontier (D i : Set (𝔼 n)))
    (hzΩ : Metric.ball z (4 * t) ⊆ (Ω : Set (𝔼 n)))
    (hzd : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z (4 * t)) (closure (D l : Set (𝔼 n)))) :
    (∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
        |w y| ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ₀ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal)) ∧
      ∀ y ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
      ∀ y' ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t,
        |w y - w y'| ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ₀ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) * dist y y' ^ (β : ℝ) := by
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  obtain ⟨v, hvae, hvc, hvb⟩ := hP hLINF Ω D hΩb hΩL hDL hDin hclear hgap γ₀ hγ₀ γ hγ hγb hγc k hk
    φ u hsol hΩc hDc hfin i c z hpl hz hzΩ hzd
  have hM : 0 ≤ C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ₀ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal) :=
    mul_nonneg hC.le (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (div_nonneg zero_le_two hγ₀.le) ENNReal.toReal_nonneg))
  exact section2_sep_holder_transfer β _ (hUo.inter Metric.isOpen_ball) w v _
    (hwC.continuousOn.mono Set.inter_subset_left) hvc
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hwae) hvae _ hM hvb

end Robin

end PaperFormalization.Internal

end
