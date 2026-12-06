module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separated local Hölder estimate, helpers: value gluing, ball bounds, phase geometry, a.e. bounds

Abstract lemmas for `section2_separated_local_holder` and its assembly: an all-pairs gluing for the frozen `section3HolderNorm`, pointwise bounds extracted from the frozen
norms, Lipschitz-to-Hölder on a ball, the phase set near one inclusion, a frontier point near a
point outside an open set, an a.e. bound from an essential-sup bound, and restricting a surface
integral to a ball. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section2 PaperFormalization.Section3

/-- Real all-pairs Hölder bound gives the frozen seminorm bound. -/
theorem section2_sep_holder_seminorm_le {n : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * dist x y ^ (β : ℝ)) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M := by
  rw [section3HolderSeminorm_le_iff_all_pairs β S f M hM]
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hf x x.2 y y.2)

/-- Pointwise sup and Hölder bounds from a bound on the frozen sup + seminorm. -/
theorem section2_sep_holder_extract {n : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : section3SupNorm S f + section3HolderSeminorm β S f ≤ ENNReal.ofReal M) :
    (∀ x ∈ S, |f x| ≤ M) ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * dist x y ^ (β : ℝ) := by
  have h1 := (section3SupNorm_le_iff S f M hM).1 (le_self_add.trans h)
  have h2 := (section3HolderSeminorm_le_iff_all_pairs β S f M hM).1 (le_add_self.trans h)
  refine ⟨fun x hx => by simpa [Real.norm_eq_abs] using h1 x hx, fun x hx y hy => ?_⟩
  have h3 := h2 ⟨x, hx⟩ ⟨y, hy⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg, ← ENNReal.ofReal_mul hM] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.rpow_nonneg dist_nonneg _))).1 h3

/-- All-pairs gluing for values: local Hölder bound at scale `s` and a sup bound. -/
theorem section2_sep_holder_value_gluing {n : ℕ} (β : ℝ≥0) (_hβ : 0 < β)
    (S : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) (A H s : ℝ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hs : 0 < s)
    (hsup : ∀ x ∈ S, |w x| ≤ A)
    (hclose : ∀ x ∈ S, ∀ y ∈ S, dist x y < s → |w x - w y| ≤ H * dist x y ^ (β : ℝ)) :
    section3HolderNorm β S w ≤ ENNReal.ofReal (A + (H + 2 * A / s ^ (β : ℝ))) := by
  have hsβ : 0 < s ^ (β : ℝ) := Real.rpow_pos_of_pos hs _
  have hM : 0 ≤ H + 2 * A / s ^ (β : ℝ) := add_nonneg hH (div_nonneg (by linarith) hsβ.le)
  have hsupN : section3SupNorm S w ≤ ENNReal.ofReal A :=
    (section3SupNorm_le_iff S w A hA).2 fun x hx => by
      rw [Real.norm_eq_abs]; exact hsup x hx
  have hsemi : section3HolderSeminorm β S w ≤ ENNReal.ofReal (H + 2 * A / s ^ (β : ℝ)) := by
    apply section2_sep_holder_seminorm_le β S w _ hM
    intro x hx y hy
    have hd : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h2A : 0 ≤ 2 * A / s ^ (β : ℝ) := div_nonneg (by linarith) hsβ.le
    by_cases hxy : dist x y < s
    · calc |w x - w y| ≤ H * dist x y ^ (β : ℝ) := hclose x hx y hy hxy
        _ ≤ (H + 2 * A / s ^ (β : ℝ)) * dist x y ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hd
    · have hsd : s ^ (β : ℝ) ≤ dist x y ^ (β : ℝ) :=
        Real.rpow_le_rpow hs.le (le_of_not_gt hxy) β.coe_nonneg
      have ha := abs_le.1 (hsup x hx)
      have hb := abs_le.1 (hsup y hy)
      have hwA : |w x - w y| ≤ 2 * A := abs_le.2 ⟨by linarith, by linarith⟩
      calc |w x - w y| ≤ 2 * A := hwA
        _ = 2 * A / s ^ (β : ℝ) * s ^ (β : ℝ) := (div_mul_cancel₀ _ hsβ.ne').symm
        _ ≤ 2 * A / s ^ (β : ℝ) * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_left hsd h2A
        _ ≤ (H + 2 * A / s ^ (β : ℝ)) * dist x y ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hd
  calc section3HolderNorm β S w = section3SupNorm S w + section3HolderSeminorm β S w := rfl
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (H + 2 * A / s ^ (β : ℝ)) := add_le_add hsupN hsemi
    _ = ENNReal.ofReal (A + (H + 2 * A / s ^ (β : ℝ))) := (ENNReal.ofReal_add hA hM).symm

theorem section2_sep_holder_le_rpow (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) {d s : ℝ}
    (hd : 0 ≤ d) (hds : d ≤ s) : d ≤ s ^ (1 - β) * d ^ β := by
  rcases hd.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow hβ0.ne', mul_zero]
  · have h1 : d = d ^ (1 - β) * d ^ β := by
      rw [← Real.rpow_add h]; simp
    have h0 : 0 ≤ 1 - β := by linarith
    calc d = d ^ (1 - β) * d ^ β := h1
      _ ≤ s ^ (1 - β) * d ^ β :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le hds h0) (Real.rpow_nonneg h.le _)

/-- Bounds on a ball from the `C¹,β` norm: values, and Lipschitz turned into Hölder. -/
theorem section2_sep_holder_ball_bounds {n : ℕ} (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (c : EuclideanSpace ℝ (Fin n)) (ρ K : ℝ) (hK : 0 ≤ K)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ Metric.ball c ρ, DifferentiableAt ℝ v x)
    (hnorm : section2C1BetaNorm β (Metric.ball c ρ) ⟨v, hv⟩ ≤ ENNReal.ofReal K) :
    (∀ x ∈ Metric.ball c ρ, |v x| ≤ K) ∧
      ∀ x ∈ Metric.ball c ρ, ∀ y ∈ Metric.ball c ρ,
        |v x - v y| ≤ K * (2 * ρ) ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by
  have h1 : section3SupNorm (Metric.ball c ρ) v ≤ ENNReal.ofReal K :=
    (le_self_add.trans le_self_add).trans hnorm
  have h2 : section3SupNorm (Metric.ball c ρ) (fderiv ℝ v) ≤ ENNReal.ofReal K :=
    (le_add_self.trans le_self_add).trans hnorm
  have hv' := (section3SupNorm_le_iff _ v K hK).1 h1
  have hd' := (section3SupNorm_le_iff _ (fderiv ℝ v) K hK).1 h2
  refine ⟨fun x hx => by simpa [Real.norm_eq_abs] using hv' x hx, ?_⟩
  intro x hx y hy
  have hlip : ‖v x - v y‖ ≤ K * ‖x - y‖ :=
    (convex_ball c ρ).norm_image_sub_le_of_norm_fderiv_le hv hd' hy hx
  have hdist : dist x y ≤ 2 * ρ := by
    have := dist_triangle_right x y c
    rw [Metric.mem_ball] at hx hy
    linarith
  have hr := section2_sep_holder_le_rpow (β : ℝ) (by exact_mod_cast hβ0) (by exact_mod_cast hβ1.le)
    dist_nonneg hdist
  rw [Real.norm_eq_abs, ← dist_eq_norm] at hlip
  calc |v x - v y| ≤ K * dist x y := hlip
    _ ≤ K * ((2 * ρ) ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ)) := mul_le_mul_of_nonneg_left hr hK
    _ = K * (2 * ρ) ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by ring

/-- The phase set meets a ball as the ball minus one closed inclusion. -/
theorem section2_sep_holder_inter_ball {X : Type*} [TopologicalSpace X] (Ω W : Set X)
    (D : Fin 2 → Set X) (i : Fin 2) (hWΩ : W ⊆ Ω)
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint W (closure (D l))) :
    (Ω \ closure (D 0 ∪ D 1)) ∩ W = W \ closure (D i) := by
  have key : ∀ x ∈ W, ∀ l : Fin 2, l ≠ i → x ∉ closure (D l) :=
    fun x hx l hl h => Set.disjoint_left.1 (hdisj l hl) hx h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, closure_union, Set.mem_union, not_or]
  constructor
  · rintro ⟨⟨_, h0, h1⟩, hW⟩
    have hall : ∀ j : Fin 2, x ∉ closure (D j) := Fin.forall_fin_two.2 ⟨h0, h1⟩
    exact ⟨hW, hall i⟩
  · rintro ⟨hW, hi⟩
    refine ⟨⟨hWΩ hW, ?_, ?_⟩, hW⟩
    · by_cases h : (0 : Fin 2) = i
      · rw [h]; exact hi
      · exact key x hW 0 h
    · by_cases h : (1 : Fin 2) = i
      · rw [h]; exact hi
      · exact key x hW 1 h

theorem section2_sep_holder_ball_subset {X : Type*} [TopologicalSpace X] (Ω W : Set X)
    (D : Fin 2 → Set X) (i : Fin 2) (hWΩ : W ⊆ Ω)
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint W (closure (D l)))
    (hdi : Disjoint W (closure (D i))) :
    W ⊆ Ω \ closure (D 0 ∪ D 1) := by
  intro x hx
  have h := section2_sep_holder_inter_ball Ω W D i hWΩ hdisj
  have hx' : x ∈ W \ closure (D i) := ⟨hx, Set.disjoint_left.1 hdi hx⟩
  rw [← h] at hx'
  exact hx'.1

/-- A point outside an open set but close to it is close to its frontier. -/
theorem section2_sep_holder_frontier_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (hD : IsOpen D) {x p : E} {s : ℝ} (hx : x ∉ D) (hp : p ∈ D)
    (hps : dist x p < s) : ∃ z ∈ frontier D, dist x z < s := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hsub : Metric.ball x s ⊆ D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · right
      intro hzc
      have hf : z ∈ frontier D := by rw [frontier, hD.interior_eq]; exact ⟨hzc, hzD⟩
      have := hcon z hf
      rw [Metric.mem_ball, dist_comm] at hz
      linarith
  have := Metric.isPreconnected_ball.subset_left_of_subset_union hD isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨p, by rw [Metric.mem_ball, dist_comm]; exact hps, hp⟩
  exact hx (this (Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hps)))

/-- Essential-sup bound gives an a.e. pointwise bound. -/
theorem section2_sep_holder_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : eLpNorm f ∞ μ ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂μ, |f x| ≤ M := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have h' := (hx.trans eLpNormEssSup_le_eLpNorm_top).trans h
  rw [Real.enorm_eq_ofReal_abs] at h'
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h'

/-- The Robin flux bound: `|-γ⁻¹ (a - b)| ≤ (2/γ) Φ` from `|a|, |b| ≤ Φ`. -/
theorem section2_sep_holder_abs_flux {γ Φ a b : ℝ} (hγ : 0 < γ) (ha : |a| ≤ Φ) (hb : |b| ≤ Φ) :
    |-γ⁻¹ * (a - b)| ≤ 2 / γ * Φ := by
  have hγi : 0 < γ⁻¹ := inv_pos.2 hγ
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  have hab : |a - b| ≤ 2 * Φ := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_neg, abs_of_pos hγi]
  calc γ⁻¹ * |a - b| ≤ γ⁻¹ * (2 * Φ) := mul_le_mul_of_nonneg_left hab hγi.le
    _ = 2 / γ * Φ := by ring

/-- An integrand vanishing off a ball can be integrated over the ball only. -/
theorem section2_sep_holder_integral_restrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S B : Set α) (hB : MeasurableSet B) (f g : α → ℝ) (hg : g =ᵐ[μ.restrict (Bᶜ ∩ S)] 0) :
    ∫ x, f x * g x ∂μ.restrict S = ∫ x, f x * g x ∂μ.restrict (S ∩ B) := by
  rw [Set.inter_comm, ← Measure.restrict_restrict hB]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  rw [← Measure.restrict_restrict hB.compl] at hg
  filter_upwards [(ae_restrict_iff' hB.compl).1 hg] with x hx hxB
  rw [hx hxB, Pi.zero_apply, mul_zero]

end PaperFormalization.Internal

end
