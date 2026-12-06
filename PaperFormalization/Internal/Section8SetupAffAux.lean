module

public import PaperFormalization.Internal.Section8SetupStatements
public import PaperFormalization.Internal.Section5MainAffReal
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # Section 8 thin-regime setup: helpers for the affine datum bounds

* `section8_aff_coeff_bounds`: `|A| ≤ 1` (convex combination of `g₀(0), g₁(0)` with weights
  `(ε/2 + Γ₁(0))/D`, `(ε/2 + Γ₀(0))/D`, `D = ε + Γ₀(0) + Γ₁(0)`), `|bₙ| ≤ γ₀⁻¹`, and
  `‖b′‖ ≤ c_T (2γ₀⁻¹L + 2γ₀⁻²|Λ|)` with `c_T = |2μ − 2γ̄⁻¹|⁻¹` off resonance, `0` at resonance.
* `section8_aff_gnew_lip`: Lipschitz bound for `g − A − ⟨b,t⟩ − bₙ(c + h) − Γ·ν/√(1 + Dh²)` with a variable
  bounded Lipschitz factor `Γ` (pattern `section5_aff_gnew_lip`). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_aff_coeff_bounds {d : ℕ} (ε μ γbar γ₀ Λ L G0 : ℝ) (Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hε : 0 < ε) (hγ₀ : 0 < γ₀) (hΓ0 : ∀ i, γ₀ ≤ Γ i 0) (hg0 : ∀ i, |g i 0| ≤ G0)
    (hgr : ∀ i, ‖gradient (g i) 0‖ ≤ L) (hΓr : ∀ i, ‖gradient (Γ i) 0‖ ≤ |Λ|) :
    |(s8AffineCoeff ε μ γbar Γ g).1| ≤ G0 ∧ |(s8AffineCoeff ε μ γbar Γ g).2.2| ≤ G0 * γ₀⁻¹ ∧
    ‖(s8AffineCoeff ε μ γbar Γ g).2.1‖ ≤
      (if μ * γbar = 1 then 0 else |2 * μ - 2 * γbar⁻¹|⁻¹) *
        (2 * γ₀⁻¹ * L + G0 * γ₀⁻¹ * (2 * γ₀⁻¹ * |Λ|)) := by
  have hΓp : ∀ i, 0 < Γ i 0 := fun i => hγ₀.trans_le (hΓ0 i)
  have hD : 0 < ε + Γ 0 0 + Γ 1 0 := by linarith [hΓp 0, hΓp 1]
  have hinv : ∀ i, (Γ i 0)⁻¹ ≤ γ₀⁻¹ := fun i => inv_anti₀ hγ₀ (hΓ0 i)
  have hinv0 : ∀ i, 0 ≤ (Γ i 0)⁻¹ := fun i => (inv_pos.2 (hΓp i)).le
  have hG0 : 0 ≤ G0 := (abs_nonneg _).trans (hg0 0)
  have hbn : |(g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)| ≤ G0 * γ₀⁻¹ := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have h2 : 2 ≤ γ₀⁻¹ * (ε + Γ 0 0 + Γ 1 0) := by
      rw [inv_mul_eq_div, le_div_iff₀ hγ₀]
      linarith [hΓ0 0, hΓ0 1]
    have h3 : |g 0 0 - g 1 0| ≤ 2 * G0 := (abs_sub _ _).trans (by linarith [hg0 0, hg0 1])
    have h4 : 2 * G0 ≤ G0 * γ₀⁻¹ * (ε + Γ 0 0 + Γ 1 0) := by
      have := mul_le_mul_of_nonneg_left h2 hG0
      linarith
    linarith
  refine ⟨?_, hbn, ?_⟩
  · have hp : 0 < ε / 2 + Γ 1 0 := by linarith [hΓp 1]
    have hq : 0 < ε / 2 + Γ 0 0 := by linarith [hΓp 0]
    have hA : (s8AffineCoeff ε μ γbar Γ g).1 =
        (g 0 0 * (ε / 2 + Γ 1 0) + g 1 0 * (ε / 2 + Γ 0 0)) / (ε + Γ 0 0 + Γ 1 0) := by
      simp only [s8AffineCoeff]
      field_simp
      ring
    rw [hA, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    calc |g 0 0 * (ε / 2 + Γ 1 0) + g 1 0 * (ε / 2 + Γ 0 0)|
        ≤ |g 0 0 * (ε / 2 + Γ 1 0)| + |g 1 0 * (ε / 2 + Γ 0 0)| := abs_add_le _ _
      _ = |g 0 0| * (ε / 2 + Γ 1 0) + |g 1 0| * (ε / 2 + Γ 0 0) := by
          rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq]
      _ ≤ G0 * (ε / 2 + Γ 1 0) + G0 * (ε / 2 + Γ 0 0) :=
          add_le_add (mul_le_mul_of_nonneg_right (hg0 0) hp.le) (mul_le_mul_of_nonneg_right (hg0 1) hq.le)
      _ = G0 * (ε + Γ 0 0 + Γ 1 0) := by ring
  · simp only [s8AffineCoeff]
    split_ifs with hres
    · simp
    · rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg _))
      have hb := hbn
      have e1 : ∀ i, ‖(Γ i 0)⁻¹ • gradient (g i) 0‖ ≤ γ₀⁻¹ * L := fun i => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv0 i)]
        exact mul_le_mul (hinv i) (hgr i) (norm_nonneg _) (inv_nonneg.2 hγ₀.le)
      have e2 : ∀ i, ‖(Γ i 0)⁻¹ • gradient (Γ i) 0‖ ≤ γ₀⁻¹ * |Λ| := fun i => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv0 i)]
        exact mul_le_mul (hinv i) (hΓr i) (norm_nonneg _) (inv_nonneg.2 hγ₀.le)
      have e3 : ‖((g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)) •
          ((Γ 0 0)⁻¹ • gradient (Γ 0) 0 - (Γ 1 0)⁻¹ • gradient (Γ 1) 0)‖ ≤
          G0 * γ₀⁻¹ * (γ₀⁻¹ * |Λ| + γ₀⁻¹ * |Λ|) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hb ((norm_sub_le _ _).trans (add_le_add (e2 0) (e2 1))) (norm_nonneg _)
          (by positivity)
      calc ‖(Γ 0 0)⁻¹ • gradient (g 0) 0 + (Γ 1 0)⁻¹ • gradient (g 1) 0 -
            ((g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)) •
              ((Γ 0 0)⁻¹ • gradient (Γ 0) 0 - (Γ 1 0)⁻¹ • gradient (Γ 1) 0)‖
          ≤ ‖(Γ 0 0)⁻¹ • gradient (g 0) 0‖ + ‖(Γ 1 0)⁻¹ • gradient (g 1) 0‖ +
            ‖((g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)) •
              ((Γ 0 0)⁻¹ • gradient (Γ 0) 0 - (Γ 1 0)⁻¹ • gradient (Γ 1) 0)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ γ₀⁻¹ * L + γ₀⁻¹ * L + G0 * γ₀⁻¹ * (γ₀⁻¹ * |Λ| + γ₀⁻¹ * |Λ|) :=
            add_le_add (add_le_add (e1 0) (e1 1)) e3
        _ = 2 * γ₀⁻¹ * L + G0 * γ₀⁻¹ * (2 * γ₀⁻¹ * |Λ|) := by ring

theorem section8_aff_gnew_lip {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (g h ν Γ Dh : EuclideanSpace ℝ (Fin d) → ℝ)
    (A bN c L M Ln Nb Λ : ℝ) (b : EuclideanSpace ℝ (Fin d)) (hΛ : 0 ≤ Λ) (hNb : 0 ≤ Nb)
    (hg : ∀ t ∈ S, ∀ t' ∈ S, |g t - g t'| ≤ L * ‖t - t'‖)
    (hh : ∀ t ∈ S, ∀ t' ∈ S, |h t - h t'| ≤ M * ‖t - t'‖)
    (hDh : ∀ t ∈ S, ∀ t' ∈ S, |Dh t - Dh t'| ≤ M * ‖t - t'‖)
    (hν : ∀ t ∈ S, ∀ t' ∈ S, |ν t - ν t'| ≤ Ln * ‖t - t'‖)
    (hν' : ∀ t ∈ S, |ν t| ≤ Nb)
    (hΓ : ∀ t ∈ S, |Γ t| ≤ Λ) (hΓL : ∀ t ∈ S, ∀ t' ∈ S, |Γ t - Γ t'| ≤ Λ * ‖t - t'‖) :
    ∀ t ∈ S, ∀ t' ∈ S,
      |(g t - A - inner ℝ b t - bN * (c + h t) - Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2))) -
        (g t' - A - inner ℝ b t' - bN * (c + h t') - Γ t' * (ν t' / Real.sqrt (1 + Dh t' ^ 2)))|
      ≤ (L + ‖b‖ + |bN| * M + Λ * (Ln + Nb * M) + Nb * Λ) * ‖t - t'‖ := by
  intro t ht t' ht'
  have h1 := hg t ht t' ht'
  have h2 := hh t ht t' ht'
  have h3 : |inner ℝ b t - inner ℝ b t'| ≤ ‖b‖ * ‖t - t'‖ := by
    rw [← inner_sub_right]
    exact abs_real_inner_le_norm b (t - t')
  have h4 := section5_aff_div_sqrt_sub_le (ν t) (ν t') (Dh t) (Dh t') Ln Nb M ‖t - t'‖
    (norm_nonneg _) hNb (hν t ht t' ht') (hν' t' ht') (hDh t ht t' ht')
  have hs : 1 ≤ Real.sqrt (1 + Dh t' ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith only [sq_nonneg (Dh t')]
  have hψ : |ν t' / Real.sqrt (1 + Dh t' ^ 2)| ≤ Nb := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < Real.sqrt (1 + Dh t' ^ 2) by linarith)]
    exact (div_le_self (abs_nonneg _) hs).trans (hν' t' ht')
  have h5 : |bN * (h t - h t')| ≤ |bN| * M * ‖t - t'‖ := by
    rw [abs_mul]; calc |bN| * |h t - h t'| ≤ |bN| * (M * ‖t - t'‖) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  have h6 : |Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2)) - Γ t' * (ν t' / Real.sqrt (1 + Dh t' ^ 2))| ≤
      Λ * ((Ln + Nb * M) * ‖t - t'‖) + Nb * (Λ * ‖t - t'‖) := by
    have e : Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2)) - Γ t' * (ν t' / Real.sqrt (1 + Dh t' ^ 2)) =
        Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2) - ν t' / Real.sqrt (1 + Dh t' ^ 2)) +
          (ν t' / Real.sqrt (1 + Dh t' ^ 2)) * (Γ t - Γ t') := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hΓ t ht) h4 (abs_nonneg _) hΛ
    · rw [abs_mul]; exact mul_le_mul hψ (hΓL t ht t' ht') (abs_nonneg _) hNb
  have e : (g t - A - inner ℝ b t - bN * (c + h t) - Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2))) -
        (g t' - A - inner ℝ b t' - bN * (c + h t') - Γ t' * (ν t' / Real.sqrt (1 + Dh t' ^ 2))) =
      (g t - g t') - (inner ℝ b t - inner ℝ b t') - bN * (h t - h t') -
        (Γ t * (ν t / Real.sqrt (1 + Dh t ^ 2)) - Γ t' * (ν t' / Real.sqrt (1 + Dh t' ^ 2))) := by ring
  rw [e]
  have tri : ∀ x y z w : ℝ, |x - y - z - w| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    calc |x - y - z - w| ≤ |x - y - z| + |w| := abs_sub _ _
      _ ≤ |x - y| + |z| + |w| := by gcongr; exact abs_sub _ _
      _ ≤ |x| + |y| + |z| + |w| := by gcongr; exact abs_sub _ _
  calc _ ≤ _ := tri _ _ _ _
    _ ≤ L * ‖t - t'‖ + ‖b‖ * ‖t - t'‖ + |bN| * M * ‖t - t'‖ +
        (Λ * ((Ln + Nb * M) * ‖t - t'‖) + Nb * (Λ * ‖t - t'‖)) := by gcongr
    _ = _ := by ring

/-- A `C¹` function on a ball with derivative norm at most `L` there is `L`-Lipschitz on the ball. -/
theorem section8_lip_of_fderiv_le {d : ℕ} {R L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R))
    (hpt : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ g t‖ ≤ L) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |g t - g t'| ≤ L * ‖t - t'‖ := by
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := Metric.isOpen_ball
  have hdiff : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, DifferentiableAt ℝ g t := fun t ht =>
    (hg.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ht)
  intro t ht t' ht'
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le hdiff hpt ht' ht
  rw [← Real.norm_eq_abs, norm_sub_rev, norm_sub_rev t t']
  simpa [norm_sub_rev] using this

/-- Constant bookkeeping for the Lipschitz bound of `gNew` (`P = L + 1`). -/
theorem section8_aff_const_le {L cB g1 Mi Mx Λa bb bn : ℝ} (hL : 0 ≤ L)
    (hcB : 0 ≤ cB) (hg1 : 0 ≤ g1) (hMi : 0 ≤ Mi) (hMx : Mi ≤ Mx) (hΛa : 0 ≤ Λa)
    (hbb : 0 ≤ bb) (hbb' : bb ≤ cB * (L + 1)) (hbn : 0 ≤ bn) (hbn' : bn ≤ g1) :
    L + bb + bn * Mi + Λa * (bb * Mi + (bb * Mi + bn) * Mi) + (bb * Mi + bn) * Λa ≤
      (1 + cB + g1 * Mx + Λa * (cB * Mx + cB * Mx * Mx + g1 * Mx) + Λa * (cB * Mx + g1)) * (L + 1) := by
  have hP1 : 1 ≤ L + 1 := by linarith
  have hP0 : 0 ≤ L + 1 := by linarith
  have hMx0 : 0 ≤ Mx := hMi.trans hMx
  have e1 : bb * Mi ≤ cB * (L + 1) * Mx := mul_le_mul hbb' hMx hMi (mul_nonneg hcB hP0)
  have e2 : bn * Mi ≤ g1 * Mx := mul_le_mul hbn' hMx hMi hg1
  have e2' : g1 * Mx ≤ g1 * Mx * (L + 1) := le_mul_of_one_le_right (mul_nonneg hg1 hMx0) hP1
  have e3 : bb * Mi * Mi ≤ cB * (L + 1) * Mx * Mx := mul_le_mul e1 hMx hMi (by positivity)
  have e4 : bn ≤ g1 * (L + 1) := hbn'.trans (le_mul_of_one_le_right hg1 hP1)
  have f1 : Λa * (bb * Mi) ≤ Λa * (cB * (L + 1) * Mx) := mul_le_mul_of_nonneg_left e1 hΛa
  have f2 : Λa * (bb * Mi * Mi) ≤ Λa * (cB * (L + 1) * Mx * Mx) := mul_le_mul_of_nonneg_left e3 hΛa
  have f3 : Λa * (bn * Mi) ≤ Λa * (g1 * Mx * (L + 1)) := mul_le_mul_of_nonneg_left (e2.trans e2') hΛa
  have f4 : Λa * bn ≤ Λa * (g1 * (L + 1)) := mul_le_mul_of_nonneg_left e4 hΛa
  calc L + bb + bn * Mi + Λa * (bb * Mi + (bb * Mi + bn) * Mi) + (bb * Mi + bn) * Λa
      = L + bb + bn * Mi + Λa * (bb * Mi) + Λa * (bb * Mi * Mi) + Λa * (bn * Mi) + Λa * (bb * Mi) +
          Λa * bn := by ring
    _ ≤ (L + 1) + cB * (L + 1) + g1 * Mx * (L + 1) + Λa * (cB * (L + 1) * Mx) +
          Λa * (cB * (L + 1) * Mx * Mx) + Λa * (g1 * Mx * (L + 1)) + Λa * (cB * (L + 1) * Mx) +
          Λa * (g1 * (L + 1)) := by linarith
    _ = _ := by ring

end PaperFormalization.Internal

end
