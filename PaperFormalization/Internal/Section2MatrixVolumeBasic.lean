module

public import PaperFormalization.Frozen.DongLiWeakIdentity
public import PaperFormalization.Frozen.DongLiDualNorm
public import PaperFormalization.Frozen.DongLiSurface
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, fixed-shape Dong–Li estimate helpers: the gradient-form Neumann identity with volume data is the
Dong–Li weak identity (`f = F`, `g ↦ -g`, boundary pairing against `ℓ`), its compatibility
condition is the identity at `ψ ≡ 1`, and the boundary datum norm is controlled by `‖ℓ‖_∞`. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_matrix_volume_fderiv_eq_inner {n : ℕ} (ψ : 𝔼 n → ℝ) (x w : 𝔼 n) :
    fderiv ℝ ψ x w = inner ℝ w (gradient ψ x) := by
  rw [real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := 𝔼 n) (x := w)
    (y := fderiv ℝ ψ x)).symm

theorem section2_matrix_volume_sum_eq_inner {n : ℕ} (ψ : 𝔼 n → ℝ) (F x : 𝔼 n) :
    ∑ i : Fin n, F i * fderiv ℝ ψ x (PiLp.single 2 i (1 : ℝ)) = inner ℝ F (gradient ψ x) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [section2_matrix_volume_fderiv_eq_inner]
  have h := EuclideanSpace.inner_single_left i (1 : ℝ) (gradient ψ x)
  simp only [EuclideanSpace.single] at h
  rw [h, Real.inner_apply]
  simp

theorem section2_matrix_volume_surface_bound
    {n : ℕ} (W : 𝒪 n)
    (hb : Bornology.IsBounded (W : Set (𝔼 n)))
    (hL : Geometry.has_lipschitz_boundary W)
    (p : ℝ) (hp : 1 < p) (q : 𝔼 n → ℝ) (hq : MemLp q ∞ (dongli_surface n W)) :
    MemLp q (ENNReal.ofReal p) (dongli_surface n W) ∧
    eLpNorm q (ENNReal.ofReal p) (dongli_surface n W) ≤
      ENNReal.ofReal (max 1 ((dongli_surface n W Set.univ).toReal ^ (1 / p))) *
        eLpNorm q ∞ (dongli_surface n W) := by
  have hs := euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hL
  let : IsFiniteMeasure (dongli_surface n W) := isFiniteMeasure_restrict.mpr hs.ne
  refine ⟨hq.mono_exponent le_top, ?_⟩
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := ENNReal.ofReal p) (q := ∞) le_top hq.aestronglyMeasurable
  have hp0 : 0 ≤ p := (lt_trans zero_lt_one hp).le
  simp only [ENNReal.toReal_ofReal hp0, ENNReal.toReal_top, div_zero, sub_zero] at hbound
  have hpow : (dongli_surface n W Set.univ) ^ (1 / p) =
      ENNReal.ofReal ((dongli_surface n W Set.univ).toReal ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hpow, mul_comm] at hbound
  exact hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem section2_matrix_volume_component_eLpNorm {n : ℕ} {μ : Measure (𝔼 n)} (pe : ℝ≥0∞)
    {F : 𝔼 n → 𝔼 n} (hF : AEStronglyMeasurable F μ) (i : Fin n) :
    eLpNorm (fun x => F x i) pe μ ≤ eLpNorm F pe μ :=
  eLpNorm_mono_ae ((EuclideanSpace.proj i : 𝔼 n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hF)
    (ae_of_all _ fun x => PiLp.norm_apply_le (F x) i)

theorem section2_matrix_volume_component_memLp {n : ℕ} {μ : Measure (𝔼 n)} {pe : ℝ≥0∞}
    {F : 𝔼 n → 𝔼 n} (hF : MemLp F pe μ) (i : Fin n) :
    MemLp (fun x => F x i) pe μ :=
  (EuclideanSpace.proj i : 𝔼 n →L[ℝ] ℝ).comp_memLp' hF

/-- The gradient-form identity with volume data is the Dong–Li weak identity with
`f = F`, `g ↦ -g` and the boundary pairing against `ℓ`. -/
theorem section2_matrix_volume_weak {n : ℕ} {p : ℝ} (K : 𝒪 n) (Du F : 𝔼 n → 𝔼 n) (g ℓ : 𝔼 n → ℝ)
    (ℓD : dongli_boundary_datum n p K)
    (hpair : ∀ ψ : dongli_smooth_tests n,
      ℓD.val ψ = ∫ x, ℓ x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n K)
    (hid : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x in (K : Set (𝔼 n)), inner ℝ (Du x) (gradient ψ x)) =
        (∫ x in (K : Set (𝔼 n)), inner ℝ (F x) (gradient ψ x)) +
        (∫ x in (K : Set (𝔼 n)), g x * ψ x) + ∫ x, ℓ x * ψ x ∂dongli_surface n K) :
    dongli_weak_identity n p K (fun i x => F x i) (fun x => -g x) ℓD Du := by
  intro ψ
  have h1 := hid (ψ : 𝔼 n → ℝ) ψ.2
  have i1 : (∫ x in (K : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (Du x)) =
      ∫ x in (K : Set (𝔼 n)), inner ℝ (Du x) (gradient (ψ : 𝔼 n → ℝ) x) :=
    integral_congr_ae (ae_of_all _ fun x => section2_matrix_volume_fderiv_eq_inner _ _ _)
  have i2 : (∫ x in (K : Set (𝔼 n)), ∑ i : Fin n,
        F x i * fderiv ℝ (ψ : 𝔼 n → ℝ) x (PiLp.single 2 i (1 : ℝ))) =
      ∫ x in (K : Set (𝔼 n)), inner ℝ (F x) (gradient (ψ : 𝔼 n → ℝ) x) :=
    integral_congr_ae (ae_of_all _ fun x => section2_matrix_volume_sum_eq_inner _ _ _)
  have i3 : (∫ x in (K : Set (𝔼 n)), -g x * (ψ : 𝔼 n → ℝ) x) =
      -∫ x in (K : Set (𝔼 n)), g x * (ψ : 𝔼 n → ℝ) x := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => neg_mul _ _)
  have i4 := hpair ψ
  show -(∫ x in (K : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (Du x)) =
    -(∫ x in (K : Set (𝔼 n)), ∑ i : Fin n,
        F x i * fderiv ℝ (ψ : 𝔼 n → ℝ) x (PiLp.single 2 i (1 : ℝ))) +
      (∫ x in (K : Set (𝔼 n)), -g x * (ψ : 𝔼 n → ℝ) x) - ℓD.val ψ
  rw [i1, i2, i3, i4]
  linarith

/-- Compatibility of the Dong–Li data follows from the identity at `ψ ≡ 1`. -/
theorem section2_matrix_volume_compat {n : ℕ} {p : ℝ} (K : 𝒪 n) (Du F : 𝔼 n → 𝔼 n) (g ℓ : 𝔼 n → ℝ)
    (ℓD : dongli_boundary_datum n p K)
    (hpair : ∀ ψ : dongli_smooth_tests n,
      ℓD.val ψ = ∫ x, ℓ x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n K)
    (hid : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x in (K : Set (𝔼 n)), inner ℝ (Du x) (gradient ψ x)) =
        (∫ x in (K : Set (𝔼 n)), inner ℝ (F x) (gradient ψ x)) +
        (∫ x in (K : Set (𝔼 n)), g x * ψ x) + ∫ x, ℓ x * ψ x ∂dongli_surface n K) :
    ℓD.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (E := 𝔼 n) (c := (1 : ℝ))⟩ = ∫ x in (K : Set (𝔼 n)), -g x := by
  rw [hpair, integral_neg]
  have h1 := hid (fun _ => 1) contDiff_const
  simp only [gradient_fun_const, inner_zero_right, integral_zero, mul_one, zero_add] at h1
  have h2 : (∫ x, ℓ x * (fun _ : 𝔼 n => (1 : ℝ)) x ∂dongli_surface n K) =
      ∫ x, ℓ x ∂dongli_surface n K := by
    simp only [mul_one]
  rw [h2]
  linarith

theorem section2_matrix_volume_ennreal (C nK : ℝ) (a b d F' G' L' : ℝ≥0∞) (hC : 0 ≤ C)
    (ha : a ≤ ENNReal.ofReal nK * F') (hb : b ≤ ENNReal.ofReal nK * G')
    (hd : d ≤ ENNReal.ofReal nK * L') :
    ENNReal.ofReal C * (a + b + d) ≤ ENNReal.ofReal (C * nK) * (F' + G' + L') := by
  rw [ENNReal.ofReal_mul hC, mul_assoc]
  gcongr ENNReal.ofReal C * ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add ha hb) hd

end PaperFormalization.Internal

end
