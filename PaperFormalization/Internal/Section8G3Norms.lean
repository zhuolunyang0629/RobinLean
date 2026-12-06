module

public import PaperFormalization.Internal.Section5UHInclusionNorms
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, the inclusion gradient estimate: Hölder bounds for the variable-coefficient flux datum

The flux `g · (vPlus − vM)` with a `β`-Hölder coefficient `g = (kᵢγᵢ)⁻¹` on `∂Dᵢ`: product rule for the
`C^β` norm, and the pairwise Hölder bound of `g` from `γᵢ` Lipschitz and bounded below. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal
open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section8_g3_flux_holderNorm_le {d : ℕ} (β : ℝ≥0) {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hST : S ⊆ closure T) {vP vM g : EuclideanSpace ℝ (Fin d) → ℝ} {K KM LM G Mg : ℝ}
    (hK : 0 ≤ K) (hKM : 0 ≤ KM) (hLM : 0 ≤ LM) (hG : 0 ≤ G) (hMg : 0 ≤ Mg)
    (hgs : ∀ x ∈ S, |g x| ≤ G)
    (hgp : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ Mg * ‖x - y‖ ^ (β : ℝ))
    (hP : section3HolderNorm β S vP ≤ ENNReal.ofReal K)
    (hMc : ContinuousOn vM (closure T))
    (hMsup : section3SupNorm T vM ≤ ENNReal.ofReal KM)
    (hMsemi : section3HolderSeminorm β T vM ≤ ENNReal.ofReal LM) :
    section3HolderNorm β S (fun x => g x * (vP x - vM x)) ≤
      ENNReal.ofReal (G * (K + KM + LM) + Mg * (K + KM)) := by
  rw [section3HolderNorm_eq_sum] at hP ⊢
  have hs_ne : section3SupNorm S vP ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hP)
  have ht_ne : section3HolderSeminorm β S vP ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self hP)
  set s := (section3SupNorm S vP).toReal with hs_def
  set t := (section3HolderSeminorm β S vP).toReal with ht_def
  have hs : section3SupNorm S vP = ENNReal.ofReal s := (ENNReal.ofReal_toReal hs_ne).symm
  have ht : section3HolderSeminorm β S vP = ENNReal.ofReal t := (ENNReal.ofReal_toReal ht_ne).symm
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hst : s + t ≤ K := by
    rw [hs, ht, ← ENNReal.ofReal_add hs0 ht0] at hP
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp hP
  have hPs : ∀ x ∈ S, |vP x| ≤ s := by
    have := (section3SupNorm_le_iff S vP s hs0).mp hs.le
    intro x hx
    simpa only [Real.norm_eq_abs] using this x hx
  have hPt := section5_incl_pairs_of_holderSeminorm_le β S vP t ht0 ht.le
  have hMs : ∀ x ∈ closure T, |vM x| ≤ KM := by
    have := (section3SupNorm_le_iff T vM KM hKM).mp hMsup
    exact section5_incl_abs_closure hMc fun x hx => by simpa only [Real.norm_eq_abs] using this x hx
  have hMt := section5_incl_pairs_closure β hMc
    (section5_incl_pairs_of_holderSeminorm_le β T vM LM hLM hMsemi)
  have hw : ∀ x ∈ S, |vP x - vM x| ≤ s + KM := fun x hx =>
    (section5_incl_abs_sub_le _ _).trans (add_le_add (hPs x hx) (hMs x (hST hx)))
  have h1 : section3SupNorm S (fun x => g x * (vP x - vM x)) ≤ ENNReal.ofReal (G * (s + KM)) := by
    rw [section3SupNorm_le_iff _ _ _ (by positivity)]
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hgs x hx) (hw x hx) (abs_nonneg _) hG
  have h2 : section3HolderSeminorm β S (fun x => g x * (vP x - vM x)) ≤
      ENNReal.ofReal (G * (t + LM) + Mg * (s + KM)) := by
    apply section5_incl_holderSeminorm_le_of_pairs β S _ _ (by positivity)
    intro x hx y hy
    have e : g x * (vP x - vM x) - g y * (vP y - vM y) =
        g x * ((vP x - vP y) - (vM x - vM y)) + (vP y - vM y) * (g x - g y) := by ring
    have hd : |(vP x - vP y) - (vM x - vM y)| ≤ (t + LM) * ‖x - y‖ ^ (β : ℝ) :=
      calc |(vP x - vP y) - (vM x - vM y)| ≤ |vP x - vP y| + |vM x - vM y| :=
            section5_incl_abs_sub_le _ _
        _ ≤ t * ‖x - y‖ ^ (β : ℝ) + LM * ‖x - y‖ ^ (β : ℝ) :=
            add_le_add (hPt x hx y hy) (hMt x (hST hx) y (hST hy))
        _ = (t + LM) * ‖x - y‖ ^ (β : ℝ) := by ring
    have hr : 0 ≤ ‖x - y‖ ^ (β : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have t1 : |g x * ((vP x - vP y) - (vM x - vM y))| ≤ G * ((t + LM) * ‖x - y‖ ^ (β : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (hgs x hx) hd (abs_nonneg _) hG
    have t2 : |(vP y - vM y) * (g x - g y)| ≤ (s + KM) * (Mg * ‖x - y‖ ^ (β : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (hw y hy) (hgp x hx y hy) (abs_nonneg _) (by positivity)
    rw [e]
    calc _ ≤ |g x * ((vP x - vP y) - (vM x - vM y))| + |(vP y - vM y) * (g x - g y)| :=
          abs_add_le _ _
      _ ≤ G * ((t + LM) * ‖x - y‖ ^ (β : ℝ)) + (s + KM) * (Mg * ‖x - y‖ ^ (β : ℝ)) :=
          add_le_add t1 t2
      _ = (G * (t + LM) + Mg * (s + KM)) * ‖x - y‖ ^ (β : ℝ) := by ring
  calc _ ≤ ENNReal.ofReal (G * (s + KM)) + ENNReal.ofReal (G * (t + LM) + Mg * (s + KM)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (G * (s + KM) + (G * (t + LM) + Mg * (s + KM))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (G * (K + KM + LM) + Mg * (K + KM)) := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_le_mul_of_nonneg_left (show s + t ≤ K from hst) hG
        have h4 := mul_le_mul_of_nonneg_left (show s ≤ K by linarith) hMg
        nlinarith [h3, h4]

theorem section8_g3_inv_pairs {d : ℕ} (β : ℝ≥0) (hβ : (β : ℝ) < 1) {S : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → ℝ} {k γ₀ Λ L : ℝ} (hk : 0 < k) (hγ₀ : 0 < γ₀) (hΛ : 0 ≤ Λ)
    (hL : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L)
    (hb : ∀ x ∈ S, γ₀ ≤ γ x) (hlip : ∀ x ∈ S, ∀ y ∈ S, |γ x - γ y| ≤ Λ * dist x y) :
    ∀ x ∈ S, ∀ y ∈ S,
      |(k * γ x)⁻¹ - (k * γ y)⁻¹| ≤ (Λ * L ^ (1 - (β : ℝ)) / (k * γ₀ ^ 2)) * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have hxp : 0 < γ x := lt_of_lt_of_le hγ₀ (hb x hx)
  have hyp : 0 < γ y := lt_of_lt_of_le hγ₀ (hb y hy)
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hdL : ‖x - y‖ ≤ L := by rw [← dist_eq_norm]; exact hL x hx y hy
  have e : (k * γ x)⁻¹ - (k * γ y)⁻¹ = (γ y - γ x) / (k * (γ x * γ y)) := by
    field_simp
  have hβ0 : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hsplit : ‖x - y‖ = ‖x - y‖ ^ (β : ℝ) * ‖x - y‖ ^ (1 - (β : ℝ)) := by
    rw [← Real.rpow_add' hd0 (by linarith)]
    simp
  have hrp : ‖x - y‖ ^ (1 - (β : ℝ)) ≤ L ^ (1 - (β : ℝ)) :=
    Real.rpow_le_rpow hd0 hdL (by linarith)
  have hnum : |γ y - γ x| ≤ Λ * ‖x - y‖ := by
    rw [abs_sub_comm, ← dist_eq_norm]; exact hlip x hx y hy
  have hden : k * γ₀ ^ 2 ≤ k * (γ x * γ y) := by
    have : γ₀ ^ 2 ≤ γ x * γ y := by
      rw [sq]; exact mul_le_mul (hb x hx) (hb y hy) hγ₀.le hxp.le
    exact mul_le_mul_of_nonneg_left this hk.le
  rw [e, abs_div, abs_of_pos (by positivity : 0 < k * (γ x * γ y))]
  calc |γ y - γ x| / (k * (γ x * γ y)) ≤ (Λ * ‖x - y‖) / (k * γ₀ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ ≤ (Λ * (‖x - y‖ ^ (β : ℝ) * L ^ (1 - (β : ℝ)))) / (k * γ₀ ^ 2) := by
        gcongr
        calc ‖x - y‖ = ‖x - y‖ ^ (β : ℝ) * ‖x - y‖ ^ (1 - (β : ℝ)) := hsplit
          _ ≤ _ := by gcongr
    _ = _ := by ring

end PaperFormalization.Internal

end
