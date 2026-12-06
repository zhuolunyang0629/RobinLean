module

public import PaperFormalization.Internal.GT836BundleStatements

/-! # Complement chart of a `C¹,β` boundary character -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal.GT836Bundle

noncomputable def normalFlip (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _) (LinearIsometryEquiv.neg ℝ)

/-- closure characterisation inside the chart cylinder -/
theorem mem_closure_iff_chart {n : ℕ} {r : ℝ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hf : ContinuousOn f (Metric.ball 0 r))
    (hiff : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) (hy : ‖y‖ < r) (hs : |s| < r) :
    x + Q.symm (WithLp.toLp 2 (y, s)) ∈ closure B ↔ f y ≤ s := by
  constructor
  · intro hcl
    by_contra hlt
    have hlt := not_le.1 hlt
    set p : EuclideanSpace ℝ (Fin n) := x + Q.symm (WithLp.toLp 2 (y, s)) with hp
    let Ψ : EuclideanSpace ℝ (Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
      fun z => Q (z - x)
    have hΨc : Continuous Ψ := Q.continuous.comp (continuous_id.sub continuous_const)
    have hΨp : Ψ p = WithLp.toLp 2 (y, s) := by simp [Ψ, hp]
    have hfst : Continuous fun z => (Ψ z).fst := (WithLp.continuous_fst ..).comp hΨc
    have hsnd : Continuous fun z => (Ψ z).snd := (WithLp.continuous_snd ..).comp hΨc
    have hp1 : (Ψ p).fst = y := by rw [hΨp]; rfl
    have hp2 : (Ψ p).snd = s := by rw [hΨp]; rfl
    have hfcont : ContinuousAt (fun z => f (Ψ z).fst) p := by
      have : ContinuousAt f (Ψ p).fst := by
        rw [hp1]
        exact hf.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hy))
      exact ContinuousAt.comp (f := fun z => (Ψ z).fst) this hfst.continuousAt
    have e1 : ∀ᶠ z in 𝓝 p, (Ψ z).snd < f (Ψ z).fst :=
      ContinuousAt.eventually_lt hsnd.continuousAt hfcont (by rw [hp2, hp1]; exact hlt)
    have e2 : ∀ᶠ z in 𝓝 p, ‖(Ψ z).fst‖ < r :=
      (hfst.norm.continuousAt).eventually_lt continuousAt_const (by rw [hp1]; exact hy)
    have e3 : ∀ᶠ z in 𝓝 p, |(Ψ z).snd| < r :=
      (hsnd.abs.continuousAt).eventually_lt continuousAt_const (by rw [hp2]; exact hs)
    have hnot : ∀ᶠ z in 𝓝 p, z ∉ B := by
      filter_upwards [e1, e2, e3] with z h1 h2 h3 hz
      have hz' : z = x + Q.symm (WithLp.toLp 2 ((Ψ z).fst, (Ψ z).snd)) := by
        have : WithLp.toLp 2 ((Ψ z).fst, (Ψ z).snd) = Ψ z := rfl
        rw [this]; simp [Ψ]
      rw [hz'] at hz
      exact absurd ((hiff _ _ h2 h3).1 hz) (not_lt.2 h1.le)
    exact (mem_closure_iff_frequently.1 hcl) (by simpa [Filter.Eventually] using hnot)
  · intro hle
    have hcont : Continuous fun e : ℝ =>
        x + Q.symm (WithLp.toLp 2 (y, s + e)) :=
      continuous_const.add (Q.symm.continuous.comp
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
          (continuous_const.add continuous_id))))
    have htend : Filter.Tendsto (fun e : ℝ => x + Q.symm (WithLp.toLp 2 (y, s + e)))
        (𝓝[>] 0) (𝓝 (x + Q.symm (WithLp.toLp 2 (y, s)))) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    refine mem_closure_of_tendsto htend ?_
    have hr : 0 < r - s := by
      have := (abs_lt.1 hs).2; linarith
    filter_upwards [Ioo_mem_nhdsGT hr] with e he
    have h1 := abs_lt.1 hs
    rw [hiff y (s + e) hy (abs_lt.2 ⟨by linarith [he.1], by linarith [he.2]⟩)]
    linarith [he.1]

theorem section2_complement_chart : section2_complement_chart_statement := by
  intro n β r M B W x hchar hx hW
  obtain ⟨hr, hM, hch⟩ := hchar
  obtain ⟨Q₀, f₀, hf0, hf1, hnorm, hiff⟩ := hch x hx
  refine ⟨Q₀.trans (normalFlip n), fun y => -f₀ y, by simp [hf0], hf1.neg, ?_, ?_⟩
  · have hd : fderiv ℝ (fun y => -f₀ y) = fun y => -fderiv ℝ f₀ y := by
      funext y; exact fderiv_fun_neg
    have hs1 : Section3.section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r)
        (fun y => -f₀ y) = Section3.section3SupNorm (Metric.ball 0 r) f₀ := by
      simp [Section3.section3SupNorm]
    have hs2 : Section3.section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r)
        (fderiv ℝ (fun y => -f₀ y)) = Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ f₀) := by
      rw [hd]; simp [Section3.section3SupNorm]
    have hs3 : Section3.section3HolderSeminorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r)
        (fderiv ℝ (fun y => -f₀ y)) =
        Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ f₀) := by
      rw [hd]
      have e : (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          -(fderiv ℝ f₀ z)) = (-1 : ℝ) • (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          fderiv ℝ f₀ z) := by
        funext z; simp
      show eHolderNorm β (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          -(fderiv ℝ f₀ z)) = eHolderNorm β (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =>
          fderiv ℝ f₀ z)
      have h := eHolderNorm_smul (r := β) (-1 : ℝ)
        (f := fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f₀ z)
      rw [e]; exact h.trans (by simp)
    rw [hs1, hs2, hs3]; exact hnorm
  · intro y t hy ht
    have hsymm : (Q₀.trans (normalFlip n)).symm (WithLp.toLp 2 (y, t)) =
        Q₀.symm (WithLp.toLp 2 (y, -t)) := rfl
    rw [hsymm]
    have hball : x + Q₀.symm (WithLp.toLp 2 (y, -t)) ∈ Metric.ball x (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
      have hn2 := WithLp.prod_norm_sq_eq_of_L2
        (WithLp.toLp 2 (y, -t) : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_neg] at hn2
      by_contra h
      have h := not_lt.1 h
      have h1 : ‖y‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg y]
      have h2 : |t| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg t]
      nlinarith [norm_nonneg (WithLp.toLp 2 (y, -t) : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))]
    have hW' : x + Q₀.symm (WithLp.toLp 2 (y, -t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
        x + Q₀.symm (WithLp.toLp 2 (y, -t)) ∈
          Metric.ball x (2 * r) \ closure (B : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← hW, Set.mem_inter_iff]
      exact (and_iff_left hball).symm
    have key := mem_closure_iff_chart hf1.continuousOn hiff y (-t) hy (by simpa using ht)
    rw [hW', Set.mem_sdiff, key]
    simp only [hball, true_and, not_le]
    constructor <;> intro h <;> linarith

end PaperFormalization.Internal.GT836Bundle
