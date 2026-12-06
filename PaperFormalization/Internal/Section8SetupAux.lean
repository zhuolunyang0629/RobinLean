module

public import PaperFormalization.Internal.Section8SetupStatements
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Section 8 thin-regime setup: small helpers for the composition

* `section8_face_bonding_mono`: the face-bonding class is monotone in `Λ`.
* `section8_setup_lip_of_supNorm`: a `C¹` function on a ball whose derivative sup-norm is at most `L` is
  `L`-Lipschitz there (mean value inequality).
* `section8_setup_holderNorm_congr`: the Hölder norm on `S` only sees the values on `S`.
* `section8_setup_amp_le`: `Λ (C/k) ≤ (1 + Λ C)/k`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_face_bonding_mono {d : ℕ} {R γ₀ Λ Λ' : ℝ} {Γ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΛ : Λ ≤ Λ') (h : s8FaceBonding R γ₀ Λ Γ) : s8FaceBonding R γ₀ Λ' Γ := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  exact ⟨fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.trans hΛ⟩, h2, fun t ht => (h3 t ht).trans hΛ,
    fun t ht t' ht' => (h4 t ht t' ht').trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))⟩

theorem section8_setup_lip_of_supNorm {d : ℕ} {R L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) {X : ℝ≥0∞} (hL : 0 ≤ L)
    (hb : Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ g) + X ≤ ENNReal.ofReal L) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |g t - g t'| ≤ L * ‖t - t'‖ := by
  have hpt : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ g t‖ ≤ L := by
    intro t ht
    have h1 : ENNReal.ofReal ‖fderiv ℝ g t‖ ≤ Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ g) :=
      le_iSup (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => ENNReal.ofReal ‖fderiv ℝ g x‖) ⟨t, ht⟩
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (h1.trans (le_self_add.trans hb))
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := Metric.isOpen_ball
  have hdiff : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ g t := fun t ht =>
    (hg.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ht)
  intro t ht t' ht'
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le hdiff hpt ht' ht
  rw [← Real.norm_eq_abs, norm_sub_rev, norm_sub_rev t t']
  simpa [norm_sub_rev] using this

theorem section8_setup_holderNorm_congr {d : ℕ} (θ : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f f' : EuclideanSpace ℝ (Fin d) → ℝ} (hff : Set.EqOn f f' S) :
    Section3.section3HolderNorm θ S f = Section3.section3HolderNorm θ S f' := by
  have h2 : ∀ x : S, f x = f' x := fun x => hff x.2
  simp only [Section3.section3HolderNorm, Section3.section3SupNorm, Section3.section3HolderSeminorm, h2]

theorem section8_setup_amp_le {Λ C k : ℝ} (hk : 0 < k) : Λ * (C / k) ≤ (1 + Λ * C) / k := by
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hk.le

end PaperFormalization.Internal

end
