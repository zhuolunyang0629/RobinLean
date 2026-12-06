module

public import PaperFormalization.Internal.DongLiSuppliedH1Basic
public import PaperFormalization.Frozen.DongLiDualNorm
import PaperFormalization.Internal.DongLiAdaptation
import PaperFormalization.Internal.DongLiC1BetaGeometry
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity

/-! Boundary flux as the positive Dong–Li datum, with zero volume data. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

private theorem section2InclusionSol_surface_bound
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

/-- Realize the Neumann flux as a boundary datum with the exact weak-identity signs. -/
theorem section2_neumann_flux_datum :
∀ (n : ℕ), 2 ≤ n →
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (p : ℝ), 1 < p → ∀ (B : 𝒪 n),
  Bornology.IsBounded (B : Set (𝔼 n)) → section2_has_c1beta_boundary β B →
  ∀ (u : ↥(Sobolev.h1_subspace B)) (q : 𝔼 n → ℝ),
  MemLp q ∞ (dongli_surface n B) → (∫ x, q x ∂dongli_surface n B) = 0 →
  (∀ ψ : dongli_smooth_tests n,
    (∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
      ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n B) →
  ∃ ℓ : dongli_boundary_datum n p B,
    (∀ ψ : dongli_smooth_tests n, ℓ.val ψ = ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n B) ∧
    ℓ.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (E := 𝔼 n) (c := (1 : ℝ))⟩ = 0 ∧
    dongli_dual_norm n p B ℓ ≤
      ENNReal.ofReal (max 1 ((dongli_surface n B Set.univ).toReal ^ (1 / p))) *
        eLpNorm q ∞ (dongli_surface n B) ∧
    dongli_weak_identity n p B (fun _ _ => 0) (fun _ => 0) ℓ u.val.snd := by
  intro n hn β hβ hβ1 p hp B hb hB u q hq hmean hweak
  have hL := dongli_supplied_h1_lipschitz hB
  have hqp := section2InclusionSol_surface_bound B hb hL p hp q hq
  obtain ⟨M, _hM, hgeom⟩ := dongli_c1beta_geometry n hn β hβ hβ1 B hb hB
  obtain ⟨R, hR, _⟩ := hgeom 1 zero_lt_one
  exact (dongli_lp_to_dual n hn p M R hp B hb hR q hqp.1).elim fun ℓ hℓ => by
    have hpair : ∀ ψ : dongli_smooth_tests n,
        ℓ.val ψ = ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n B := hℓ.1
    refine ⟨ℓ, hpair, ?_, hℓ.2.trans hqp.2, ?_⟩
    · rw [hpair]
      simpa only [mul_one] using hmean
    · intro ψ
      have hh := hweak ψ
      rw [← hpair ψ] at hh
      simp only [zero_mul, Finset.sum_const_zero, integral_zero,
        neg_zero, zero_add, zero_sub]
      exact congrArg Neg.neg hh

end PaperFormalization.Internal

end
