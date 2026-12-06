module

public import PaperFormalization.Internal.DongLiSuppliedH1
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2MatrixVolumeBasic
import PaperFormalization.Internal.DongLiAdaptation
import PaperFormalization.Internal.DongLiC1BetaGeometry
import PaperFormalization.Internal.DongLiSuppliedH1Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! GT 8.36 route: the fixed-shape Dong–Li `W^{1,p}` estimate with volume data
(`section2_fixed_shape_e1_volume_statement`), conditional on the exact Dong–Li premise. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Fixed-shape Dong–Li estimate (`section2_fixed_shape_e1_volume_statement`): fixed-shape Dong–Li estimate with volume
data for the supplied `H¹` solution, after centring; the constant depends only on `(n, β, p, K)`. -/
theorem section2_fixed_shape_e1_volume :
  dongli_thm26_identity_statement →
  ∀ (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (p : ℝ), (n : ℝ) / ((n : ℝ) - 1) < p → 2 ≤ p →
  ∀ (K : 𝒪 n), Bornology.IsBounded (K : Set (𝔼 n)) → IsConnected (K : Set (𝔼 n)) →
  section2_has_c1beta_boundary β K →
  let σK := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict (frontier (K : Set (𝔼 n)))
  ∃ N : ℝ, 0 < N ∧
  ∀ (v : ↥(Sobolev.h1_subspace K)) (F : 𝔼 n → 𝔼 n) (g ℓ : 𝔼 n → ℝ),
  MemLp F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) →
  MemLp g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K : Set (𝔼 n))) →
  MemLp ℓ ∞ σK →
  (∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
    (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
      (∫ x, inner ℝ (F x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) +
      (∫ x, g x * ψ x ∂volume.restrict (K : Set (𝔼 n))) + ∫ x, ℓ x * ψ x ∂σK) →
  let c := (volume (K : Set (𝔼 n))).toReal⁻¹ * ∫ x in (K : Set (𝔼 n)), (v.val.fst : 𝔼 n → ℝ) x
  MemLp (fun x => (v.val.fst : 𝔼 n → ℝ) x - c) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
  MemLp (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
  eLpNorm (fun x => (v.val.fst : 𝔼 n → ℝ) x - c) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) +
    eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ≤
      ENNReal.ofReal N * (eLpNorm F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) +
        eLpNorm g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K : Set (𝔼 n))) +
          eLpNorm ℓ ∞ σK) := by
  intro hE1 n hn β hβ hβ1 p hpthresh hp2 K hb hc hK σK
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  have hL := dongli_supplied_h1_lipschitz hK
  obtain ⟨M, _hM, hgeom⟩ := dongli_c1beta_geometry n hn β hβ hβ1 K hb hK
  obtain ⟨R, hR, _⟩ := hgeom 1 zero_lt_one
  obtain ⟨C, hC0, hC⟩ := dongli_e1_to_supplied_h1 hE1 n hn β hβ hβ1 p hp2 hpthresh K hb hc hK
  let Kσ : ℝ := max 1 ((dongli_surface n K Set.univ).toReal ^ (1 / p))
  have hKσ : 1 ≤ Kσ := le_max_left _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnK : 1 ≤ (n : ℝ) * Kσ := one_le_mul_of_one_le_of_one_le hn1 hKσ
  refine ⟨C * ((n : ℝ) * Kσ), mul_pos hC0 (by positivity), ?_⟩
  intro v F g ℓ hF hg hℓ hid c
  have hℓ' : MemLp ℓ ∞ (dongli_surface n K) := hℓ
  have hid' : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x in (K : Set (𝔼 n)), inner ℝ ((v.val.snd : 𝔼 n → 𝔼 n) x) (gradient ψ x)) =
        (∫ x in (K : Set (𝔼 n)), inner ℝ (F x) (gradient ψ x)) +
        (∫ x in (K : Set (𝔼 n)), g x * ψ x) + ∫ x, ℓ x * ψ x ∂dongli_surface n K := hid
  have hℓp := section2_matrix_volume_surface_bound K hb hL p hp1 ℓ hℓ'
  obtain ⟨ℓD, hpair, hdual⟩ := dongli_lp_to_dual n hn p M R hp1 K hb hR ℓ hℓp.1
  have hgN : MemLp (fun x => -g x) (ENNReal.ofReal (p * n / (p + n)))
      (volume.restrict (K : Set (𝔼 n))) := hg.neg
  have hcompat := section2_matrix_volume_compat K _ F g ℓ ℓD hpair hid'
  have hweak := section2_matrix_volume_weak K _ F g ℓ ℓD hpair hid'
  have h := hC v (fun i x => F x i) (fun x => -g x) ℓD
    (fun i => section2_matrix_volume_component_memLp hF i) hgN hcompat hweak
  have hsum : (∑ i : Fin n, eLpNorm (fun x => F x i) (ENNReal.ofReal p)
      (volume.restrict (K : Set (𝔼 n)))) ≤
      ENNReal.ofReal ((n : ℝ) * Kσ) * eLpNorm F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) := by
    calc (∑ i : Fin n, eLpNorm (fun x => F x i) (ENNReal.ofReal p)
          (volume.restrict (K : Set (𝔼 n)))) ≤
          ∑ _i : Fin n, eLpNorm F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) :=
          Finset.sum_le_sum fun i _ => section2_matrix_volume_component_eLpNorm _ hF.aestronglyMeasurable i
      _ = (n : ℝ≥0∞) * eLpNorm F (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hKσ)
  have hgle : eLpNorm (fun x => -g x) (ENNReal.ofReal (p * n / (p + n)))
      (volume.restrict (K : Set (𝔼 n))) ≤ ENNReal.ofReal ((n : ℝ) * Kσ) *
        eLpNorm g (ENNReal.ofReal (p * n / (p + n))) (volume.restrict (K : Set (𝔼 n))) := by
    rw [show (fun x => -g x) = -g from rfl, eLpNorm_neg]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hnK
  have hℓle : dongli_dual_norm n p K ℓD ≤ ENNReal.ofReal ((n : ℝ) * Kσ) * eLpNorm ℓ ∞
      (dongli_surface n K) := by
    refine hdual.trans (hℓp.2.trans ?_)
    gcongr
    exact le_mul_of_one_le_left (by positivity) hn1
  have hfin := section2_matrix_volume_ennreal C ((n : ℝ) * Kσ) _ _ _ _ _ _ hC0.le hsum hgle hℓle
  exact ⟨h.1.1, h.1.2.1, h.2.trans hfin⟩

end PaperFormalization.Internal

end
