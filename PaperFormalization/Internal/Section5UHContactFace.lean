module

public import PaperFormalization.Internal.Section5UHContactChart
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Section 5 (Lemma 5.5): one-face sidedness -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
section Face

variable {n : ℕ}

theorem section5_face_sidedness
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (Q₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf0 : f 0 = 0)
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r₀))
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r₀ → |t| < r₀ →
      ((0 : EuclideanSpace ℝ (Fin n)) + Q₀.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → 2 * r ≤ ρ →
      ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
        (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R₀ : ℝ), r ≤ R₀ →
        ContinuousOn h (Metric.ball 0 R₀) → h 0 = 0 →
        HasFDerivAt h (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 →
        (∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < R₀ →
          Q.symm (WithLp.toLp 2 (y, h y)) ∈ frontier B) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |h y| < r / 3) ∧
          ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
            (Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ 0 < σ * (t - h y)) := by
  have hcont : ContinuousAt (fderiv ℝ f) 0 :=
    ((hfC.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨ρ', hρ'pos, hρ'⟩ := Metric.continuousAt_iff.1 hcont (1 / 4) (by norm_num)
  refine ⟨min ρ' r₀, lt_min hρ'pos hr₀, ?_⟩
  intro r hr h2r Q h R₀ hrR hhc hh0 hhd hfr
  have hρ1 : min ρ' r₀ ≤ ρ' := min_le_left _ _
  have hρ2 : min ρ' r₀ ≤ r₀ := min_le_right _ _
  -- the derivative of the chart function
  set Φ := section5CPhi Q₀ f with hΦ
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := section5CSnd Q₀ - (fderiv ℝ f 0).comp (section5CFst Q₀) with hℓ
  have hΦ0 : HasFDerivAt Φ ℓ 0 := by
    have := section5CPhi_hasFDerivAt Q₀ hfC (z := 0) (by simpa using hr₀)
    simpa using this
  have hfst : ∀ z, ‖(Q₀ z).fst‖ ≤ ‖z‖ := fun z => by
    simpa using (WithLp.norm_fst_le (x := Q₀ z))
  have hsnd : ∀ z, |(Q₀ z).snd| ≤ ‖z‖ := fun z => by
    simpa using (WithLp.norm_snd_le (x := Q₀ z))
  have hDerr : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < min ρ' r₀ →
      ∀ w, |(section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) w - ℓ w| ≤ ‖w‖ / 4 := by
    intro z hz w
    have hy : dist (Q₀ z).fst 0 < ρ' := by
      rw [dist_zero_right]; exact lt_of_le_of_lt (hfst z) (lt_of_lt_of_le hz hρ1)
    have h1 := hρ' hy
    have e : (section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) w - ℓ w =
        -((fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0) (section5CFst Q₀ w)) := by
      simp [hℓ]
    rw [e, abs_neg]
    calc |(fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0) (section5CFst Q₀ w)|
        ≤ ‖fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0‖ * ‖section5CFst Q₀ w‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 4) * ‖w‖ := by
          apply mul_le_mul (by rw [← dist_eq_norm]; exact h1.le) _ (norm_nonneg _) (by norm_num)
          rw [section5CFst_apply]; exact (hfst w)
      _ = ‖w‖ / 4 := by ring
  -- vertical and horizontal directions
  set e : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have he1 : ‖e‖ = 1 := section5F_norm_vert Q
  -- ℓ kills the horizontal plane of Q
  have hℓP : ∀ v : EuclideanSpace ℝ (Fin (n - 1)), ℓ (Q.symm (WithLp.toLp 2 (v, 0))) = 0 := by
    intro v
    let L : EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
    have hL : ∀ p, L p = Q.symm (WithLp.toLp 2 p) := fun p => rfl
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n - 1)) => (y, h y))
        ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_id 0).prodMk hhd
    have hH : HasFDerivAt (fun y => L (y, h y))
        (L.comp ((ContinuousLinearMap.id ℝ _).prod 0)) 0 :=
      HasFDerivAt.comp 0 L.hasFDerivAt hp
    have hH0 : (fun y : EuclideanSpace ℝ (Fin (n - 1)) => L (y, h y)) 0 = 0 := by
      simp [hL, hh0]
    have hΦ0' : HasFDerivAt Φ ℓ ((fun y : EuclideanSpace ℝ (Fin (n - 1)) => L (y, h y)) 0) := by
      rw [hH0]; exact hΦ0
    have hG : HasFDerivAt (Φ ∘ fun y => L (y, h y))
        (ℓ.comp (L.comp ((ContinuousLinearMap.id ℝ _).prod 0))) 0 :=
      HasFDerivAt.comp 0 hΦ0' hH
    have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), (Φ ∘ fun y => L (y, h y)) y = 0 := by
      have hhc0 : ContinuousAt h 0 :=
        hhc.continuousAt (Metric.ball_mem_nhds 0 (lt_of_lt_of_le hr hrR))
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hhc0 (r₀ / 2) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (n - 1)))
        (lt_min hδ (lt_min (half_pos hr₀) (lt_of_lt_of_le hr hrR)))] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hyδ : dist y 0 < δ := by rw [dist_zero_right]; exact lt_of_lt_of_le hy (min_le_left _ _)
      have hy2 : ‖y‖ < r₀ / 2 := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _))
      have hyR : ‖y‖ < R₀ := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
      have hhy : |h y| < r₀ / 2 := by
        have := hδ' hyδ
        rwa [hh0, Real.dist_eq, sub_zero] at this
      simp only [Function.comp, hL]
      have hnorm := section5F_norm_le Q y (h y)
      exact section5C_frontier_zero Q₀ hB hfC hchart (hfr y hyR)
        ((hfst _).trans_lt (by linarith)) ((hsnd _).trans_lt (by linarith))
    have hG0 : HasFDerivAt (Φ ∘ fun y => L (y, h y))
        (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin (n - 1)))).congr_of_eventuallyEq hev
    have := congrArg (fun A => A v) (hG.unique hG0)
    simpa [hL] using this
  -- the normal derivative has size at least one
  have hℓe : 1 ≤ |ℓ e| := by
    set w₀ := Q₀.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with hw₀
    have h1 : ℓ w₀ = 1 := by simp [hℓ, hw₀, section5CSnd_apply, section5CFst_apply]
    have h2 : w₀ = Q.symm (WithLp.toLp 2 ((Q w₀).fst, 0)) + (Q w₀).snd • e := by
      rw [he, ← section5F_split, section5C_decomp]
    have h3 : ℓ w₀ = (Q w₀).snd * ℓ e := by
      conv_lhs => rw [h2]
      rw [map_add, hℓP, map_smul, smul_eq_mul, zero_add]
    have h4 : |(Q w₀).snd| ≤ 1 := by
      have := WithLp.norm_snd_le (x := Q w₀)
      rw [LinearIsometryEquiv.norm_map, hw₀, section5F_norm_vert Q₀] at this
      simpa using this
    rw [h1] at h3
    have h5 : (1 : ℝ) = |(Q w₀).snd| * |ℓ e| := by rw [← abs_mul, ← h3]; simp
    linarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg (ℓ e))]
  obtain ⟨σ, hσ, hσℓ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 ≤ σ * ℓ e := by
    rcases le_abs'.1 hℓe with h' | h'
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun z =>
    section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀) with hD
  have hvert : ∀ z, ‖z‖ < min ρ' r₀ → 3 / 4 ≤ σ * D z e := by
    intro z hz
    have h1 := hDerr z hz e
    rw [he1] at h1
    have h2 : |σ * (D z e - ℓ e)| ≤ 1 / 4 := by
      rw [abs_mul, hσabs, one_mul]; linarith
    have := abs_le.1 h2
    linarith [this.1]
  have hhoriz : ∀ z, ‖z‖ < min ρ' r₀ → ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      |D z (Q.symm (WithLp.toLp 2 (v, 0)))| ≤ ‖v‖ / 4 := by
    intro z hz v
    have h1 := hDerr z hz (Q.symm (WithLp.toLp 2 (v, 0)))
    rw [hℓP, sub_zero, section5F_norm_horiz] at h1
    exact h1
  have hcyl : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < min ρ' r₀ → ‖(Q₀ z).fst‖ < r₀ :=
    fun z hz => (hfst z).trans_lt (lt_of_lt_of_le hz hρ2)
  have hzs : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ), ‖y‖ < r → |s| < r →
      ‖Q.symm (WithLp.toLp 2 (y, s))‖ < min ρ' r₀ := by
    intro y s hy hs
    have := section5F_norm_le Q y s
    linarith
  have hline : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r →
      ∀ s₁ ∈ Set.Ioo (-r) r, ∀ s₂ ∈ Set.Ioo (-r) r, s₁ ≤ s₂ →
      3 / 4 * (s₂ - s₁) ≤ σ * (Φ (Q.symm (WithLp.toLp 2 (y, s₂))) -
        Φ (Q.symm (WithLp.toLp 2 (y, s₁)))) := by
    intro y hy
    refine section5F_line_mono (ϕ := fun s => Φ (Q.symm (WithLp.toLp 2 (y, s))))
      (ϕ' := fun s => D (Q.symm (WithLp.toLp 2 (y, s))) e) hσ ?_ ?_
    · intro s hs
      have hzz := hzs y s hy (abs_lt.2 ⟨hs.1, hs.2⟩)
      have hΦd := section5CPhi_hasFDerivAt Q₀ hfC (hcyl _ hzz)
      have hl : HasDerivAt (fun s : ℝ => Q.symm (WithLp.toLp 2 (y, s))) e s := by
        have : (fun s : ℝ => Q.symm (WithLp.toLp 2 (y, s))) =
            fun s => Q.symm (WithLp.toLp 2 (y, 0)) + s • e := funext (section5F_split Q y)
        rw [this]
        simpa using ((hasDerivAt_id s).smul_const e).const_add (Q.symm (WithLp.toLp 2 (y, 0)))
      exact hΦd.comp_hasDerivAt s hl
    · intro s hs
      exact hvert _ (hzs y s hy (abs_lt.2 ⟨hs.1, hs.2⟩))
  have hhor : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r →
      |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| ≤ ‖y‖ / 4 := by
    intro y hy
    set Py := Q.symm (WithLp.toLp 2 (y, 0)) with hPy
    have hPn : ‖Py‖ = ‖y‖ := section5F_norm_horiz Q y
    have hzn : ∀ l ∈ Set.Icc (0 : ℝ) 1, ‖l • Py‖ < min ρ' r₀ := by
      intro l hl
      rw [norm_smul, hPn, Real.norm_eq_abs, abs_of_nonneg hl.1]
      calc l * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hl.2
        _ < min ρ' r₀ := by linarith
    have hχ : ∀ l ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun l : ℝ => Φ (l • Py)) (D (l • Py) Py) (Set.Icc 0 1) l := by
      intro l hl
      have hΦd := section5CPhi_hasFDerivAt Q₀ hfC (hcyl _ (hzn l hl))
      have hl' : HasDerivAt (fun l : ℝ => l • Py) Py l := by
        simpa using (hasDerivAt_id l).smul_const Py
      exact (hΦd.comp_hasDerivAt l hl').hasDerivWithinAt
    have hb : ∀ l ∈ Set.Icc (0 : ℝ) 1, ‖D (l • Py) Py‖ ≤ ‖y‖ / 4 := by
      intro l hl
      rw [Real.norm_eq_abs]
      exact hhoriz (l • Py) (hzn l hl) y
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hχ hb (convex_Icc 0 1)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    have h0 : Φ ((0 : ℝ) • Py) = 0 := by simp [hΦ, section5CPhi, hf0]
    simp only [one_smul, h0, sub_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
    exact this
  have hzero : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |h y| < r →
      Φ (Q.symm (WithLp.toLp 2 (y, h y))) = 0 ∧ |h y| < r / 3 := by
    intro y hy hhy
    have hyR : ‖y‖ < R₀ := lt_of_lt_of_le hy hrR
    have hzz := hzs y (h y) hy hhy
    have h0 : Φ (Q.symm (WithLp.toLp 2 (y, h y))) = 0 :=
      section5C_frontier_zero Q₀ hB hfC hchart (hfr y hyR) (hcyl _ hzz)
        ((hsnd _).trans_lt (lt_of_lt_of_le hzz hρ2))
    refine ⟨h0, ?_⟩
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
    have hhmem : h y ∈ Set.Ioo (-r) r := ⟨(abs_lt.1 hhy).1, (abs_lt.1 hhy).2⟩
    have hab := hhor y hy
    have hn : |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| < r / 4 := by linarith
    rcases le_total 0 (h y) with hle | hle
    · have := hline y hy 0 h0mem (h y) hhmem hle
      rw [h0] at this
      have e1 : σ * (0 - Φ (Q.symm (WithLp.toLp 2 (y, 0)))) ≤
          |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := by
        rw [zero_sub, mul_neg, ← neg_mul]
        calc -σ * Φ (Q.symm (WithLp.toLp 2 (y, 0))) ≤ |-σ * Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := le_abs_self _
          _ = |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := by rw [abs_mul, abs_neg, hσabs, one_mul]
      rw [abs_of_nonneg hle]
      linarith
    · have := hline y hy (h y) hhmem 0 h0mem hle
      rw [h0] at this
      have e1 : σ * (Φ (Q.symm (WithLp.toLp 2 (y, 0))) - 0) ≤
          |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := by
        rw [sub_zero]
        calc σ * Φ (Q.symm (WithLp.toLp 2 (y, 0))) ≤ |σ * Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := le_abs_self _
          _ = |Φ (Q.symm (WithLp.toLp 2 (y, 0)))| := by rw [abs_mul, hσabs, one_mul]
      rw [abs_of_nonpos hle]
      linarith
  have hbound : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |h y| < r := by
    intro y hy
    by_contra hge
    push_neg at hge
    have hcg : ContinuousOn (fun l : ℝ => |h (l • y)|) (Set.Icc 0 1) := by
      refine continuous_abs.comp_continuousOn (hhc.comp (by fun_prop : Continuous fun l : ℝ => l • y).continuousOn ?_)
      intro l hl
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1]
      calc l * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hl.2
        _ < R₀ := lt_of_lt_of_le hy hrR
    have hmem : r / 2 ∈ Set.Icc ((fun l : ℝ => |h (l • y)|) 0) ((fun l : ℝ => |h (l • y)|) 1) := by
      simp only [zero_smul, one_smul, hh0, abs_zero]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc zero_le_one hcg hmem
    have hln : ‖l • y‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1]
      calc l * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hl.2
        _ < r := hy
    have := (hzero (l • y) hln (by simp only at hgl; rw [hgl]; linarith)).2
    simp only at hgl
    rw [hgl] at this
    linarith
  refine ⟨σ, hσ, fun y hy => (hzero y hy (hbound y hy)).2, ?_⟩
  intro y t hy ht
  have hzt := hzs y t hy ht
  rw [section5C_mem_iff Q₀ hchart (hcyl _ hzt) ((hsnd _).trans_lt (lt_of_lt_of_le hzt hρ2))]
  show 0 < Φ (Q.symm (WithLp.toLp 2 (y, t))) ↔ _
  have hz0 := (hzero y hy (hbound y hy)).1
  have hhmem : h y ∈ Set.Ioo (-r) r := ⟨(abs_lt.1 (hbound y hy)).1, (abs_lt.1 (hbound y hy)).2⟩
  have htmem : t ∈ Set.Ioo (-r) r := ⟨(abs_lt.1 ht).1, (abs_lt.1 ht).2⟩
  rcases lt_trichotomy t (h y) with hlt | heq | hgt
  · have := hline y hy t htmem (h y) hhmem hlt.le
    rw [hz0] at this
    rcases hσ with rfl | rfl <;> constructor <;> intro hh <;> linarith
  · subst heq
    rw [hz0]
    simp
  · have := hline y hy (h y) hhmem t htmem hgt.le
    rw [hz0] at this
    rcases hσ with rfl | rfl <;> constructor <;> intro hh <;> linarith

end Face

end PaperFormalization.Internal
