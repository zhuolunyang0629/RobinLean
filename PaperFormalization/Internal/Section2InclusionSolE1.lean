module

public import PaperFormalization.Internal.Section2InclusionSolFlux
public import PaperFormalization.Internal.DongLiSuppliedH1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed-domain, zero-volume-data Dong–Li estimate, conditional on the exact Dong–Li premise. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Centering the supplied H¹ solution gives the fixed-shape Dong–Li flux estimate. -/
theorem section2_fixed_shape_e1_estimate :
∀ (_hE1 : dongli_thm26_identity_statement)
  (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : 𝒪 n),
  Bornology.IsBounded (B : Set (𝔼 n)) → IsConnected (B : Set (𝔼 n)) →
  section2_has_c1beta_boundary β B →
  let p : ℝ := (n : ℝ) / (1 - (β : ℝ))
  ∃ N : ℝ, 0 < N ∧ ∀ (u : ↥(Sobolev.h1_subspace B)) (q : 𝔼 n → ℝ),
    MemLp q ∞ (dongli_surface n B) → (∫ x, q x ∂dongli_surface n B) = 0 →
    (∀ ψ : dongli_smooth_tests n,
      (∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
        ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂dongli_surface n B) →
    let c := (volume (B : Set (𝔼 n))).toReal⁻¹ *
      (∫ x in (B : Set (𝔼 n)), u.val.fst x)
    dongli_w1p n p B (fun x => u.val.fst x - c) u.val.snd ∧
    dongli_w1p_norm n p B (fun x => u.val.fst x - c) u.val.snd ≤
      ENNReal.ofReal N * eLpNorm q ∞ (dongli_surface n B) := by
  intro hE1 n hn β hβ hβ1 B hb hc hB
  dsimp only
  let p : ℝ := (n : ℝ) / (1 - (β : ℝ))
  let K : ℝ := max 1 ((dongli_surface n B Set.univ).toReal ^ (1 / p))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 1 - (β : ℝ) := by exact sub_pos.mpr (by exact_mod_cast hβ1)
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  have hnp : (n : ℝ) < p := by
    apply (lt_div_iff₀ hden).mpr
    have hprod : 0 < (n : ℝ) * (β : ℝ) :=
      mul_pos (lt_of_lt_of_le (by norm_num) hn2) hβr
    nlinarith only [hprod]
  have hp : 2 ≤ p := hn2.trans hnp.le
  have hpthresh : (n : ℝ) / ((n : ℝ) - 1) < p := by
    exact (div_le_self (by positivity : (0 : ℝ) ≤ n) (by linarith only [hn2])).trans_lt hnp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (dongli_e1_to_supplied_h1 hE1 n hn β hβ hβ1 p hp hpthresh B hb hc hB).elim
    fun C hC => by
      refine ⟨C * K, mul_pos hC.1 hK, ?_⟩
      intro u q hq hmean hweak
      exact (section2_neumann_flux_datum n hn β hβ hβ1 p hp1 B hb hB u q hq hmean hweak).elim
        fun ℓ hℓ => by
          have hcompat : ℓ.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
              (E := 𝔼 n) (c := (1 : ℝ))⟩ =
              ∫ _x in (B : Set (𝔼 n)), (0 : ℝ) := by
            simpa only [integral_zero] using hℓ.2.1
          have h := hC.2 u (fun _ _ => 0) (fun _ => 0) ℓ
            (fun _ => MemLp.zero) MemLp.zero hcompat hℓ.2.2.2
          refine ⟨h.1, h.2.trans ?_⟩
          simp only [eLpNorm_fun_zero, Finset.sum_const_zero, zero_add]
          calc
            ENNReal.ofReal C * dongli_dual_norm n p B ℓ ≤
                ENNReal.ofReal C * (ENNReal.ofReal K * eLpNorm q ∞ (dongli_surface n B)) :=
              mul_le_mul_right hℓ.2.2.1 _
            _ = ENNReal.ofReal (C * K) * eLpNorm q ∞ (dongli_surface n B) := by
              rw [ENNReal.ofReal_mul hC.1.le, mul_assoc]

end PaperFormalization.Internal

end
