module

public import PaperFormalization.Internal.Section5UHContactChart
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # DATUM: one-sided position of an open set along a transversal face (Theorems 1.1 / 1.5)

`D` has a `C¹` graph chart at `0` (`0 + Q₀ᵀ(y, t) ∈ D ↔ f y < t`), and a face `τ ↦ c₀ + Qᵀ(τ, k τ)`, differentiable
at `τ₀` and through `0` there, lies in `∂D` near `τ₀`. The chart function `F = (Q₀ ·).snd - f (Q₀ ·).fst` vanishes
on the face, so `DF(0)` kills the face tangent `Qᵀ(v, Dk v)`; as `DF(0)(Q₀ᵀ(0, 1)) = 1`, `DF(0)` does not kill
`e = Qᵀ(0, 1)`. By continuity of `Df` the sign of `DF(·) e` is locally constant, and it is fixed by one point
`-(sσ) e ∉ D`. Hence `F` increases in the direction `σ e` near `0`, so `face(τ) + (sσ) e ∈ D` for all `τ` near
`τ₀` and all small `s > 0`. -/

set_option autoImplicit false

public section

open Filter
open scoped Topology

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- Local one-sidedness along a transversal face. -/
theorem section5_main_datum_side {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (Q₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r₀))
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r₀ → |t| < r₀ →
      ((0 : EuclideanSpace ℝ (Fin n)) + Q₀.symm (WithLp.toLp 2 (y, t)) ∈ D ↔ f y < t))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c₀ : EuclideanSpace ℝ (Fin n)) {k : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {τ₀ : EuclideanSpace ℝ (Fin (n - 1))} {A : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ}
    (hkd : HasFDerivAt k A τ₀)
    (h0 : c₀ + Q.symm (WithLp.toLp 2 (τ₀, k τ₀)) = 0)
    (hfr : ∀ᶠ τ in 𝓝 τ₀, c₀ + Q.symm (WithLp.toLp 2 (τ, k τ)) ∈ frontier D)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hout : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      -((s * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ∉ D) :
    ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n - 1)) in 𝓝 (0, τ₀), 0 < z.1 →
      c₀ + Q.symm (WithLp.toLp 2 (z.2, k z.2)) +
        (z.1 * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) ∈ D := by
  set e : EuclideanSpace ℝ (Fin n) :=
    Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have he1 : ‖e‖ = 1 := section5F_norm_vert Q
  set F := section5CPhi Q₀ f with hF
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    section5CSnd Q₀ - (fderiv ℝ f 0).comp (section5CFst Q₀) with hℓ
  have hfst : ∀ z, ‖(Q₀ z).fst‖ ≤ ‖z‖ := fun z => by
    simpa using (WithLp.norm_fst_le (x := Q₀ z))
  have hsnd : ∀ z, |(Q₀ z).snd| ≤ ‖z‖ := fun z => by
    simpa using (WithLp.norm_snd_le (x := Q₀ z))
  have hF0 : HasFDerivAt F ℓ 0 := by
    have := section5CPhi_hasFDerivAt Q₀ hfC (z := 0) (by simpa using hr₀)
    simpa using this
  -- the face map, its derivative, and the vanishing of `F` along it
  let Ψ : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hΨ : ∀ p, Ψ p = Q.symm (WithLp.toLp 2 p) := fun p => rfl
  have hΦd : HasFDerivAt (fun τ => c₀ + Q.symm (WithLp.toLp 2 (τ, k τ)))
      (Ψ.comp ((ContinuousLinearMap.id ℝ _).prod A)) τ₀ := by
    have hp := (hasFDerivAt_id τ₀).prodMk hkd
    exact (Ψ.hasFDerivAt.comp τ₀ hp).const_add c₀
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ τ in 𝓝 τ₀, ‖c₀ + Q.symm (WithLp.toLp 2 (τ, k τ))‖ < δ := by
    intro δ hδ
    have hc := hΦd.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hc] with τ hτ
    rw [h0, dist_zero_right] at hτ
    exact hτ
  have hzeroF : ∀ z, ‖z‖ < r₀ → z ∈ frontier D → F z = 0 := fun z hz hzf =>
    section5C_frontier_zero Q₀ hD hfC hchart hzf ((hfst z).trans_lt hz) ((hsnd z).trans_lt hz)
  have hev : ∀ᶠ τ in 𝓝 τ₀, (F ∘ fun τ => c₀ + Q.symm (WithLp.toLp 2 (τ, k τ))) τ = 0 := by
    filter_upwards [hsmall r₀ hr₀, hfr] with τ h1 h2
    exact hzeroF _ h1 h2
  have hFΦ : HasFDerivAt (F ∘ fun τ => c₀ + Q.symm (WithLp.toLp 2 (τ, k τ)))
      (ℓ.comp (Ψ.comp ((ContinuousLinearMap.id ℝ _).prod A))) τ₀ := by
    have hF' : HasFDerivAt F ℓ (c₀ + Q.symm (WithLp.toLp 2 (τ₀, k τ₀))) := by rw [h0]; exact hF0
    exact hF'.comp τ₀ hΦd
  have hG0 : HasFDerivAt (F ∘ fun τ => c₀ + Q.symm (WithLp.toLp 2 (τ, k τ)))
      (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) τ₀ :=
    (hasFDerivAt_const (0 : ℝ) τ₀).congr_of_eventuallyEq hev
  have hℓT : ∀ v, ℓ (Q.symm (WithLp.toLp 2 (v, A v))) = 0 := by
    intro v
    have := congrArg (fun B => B v) (hFΦ.unique hG0)
    simpa [hΨ] using this
  -- transversality: `ℓ e ≠ 0`
  have hℓe : ℓ e ≠ 0 := by
    set w₀ := Q₀.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with hw₀
    have h1 : ℓ w₀ = 1 := by simp [hℓ, hw₀, section5CSnd_apply, section5CFst_apply]
    have h2 : w₀ = Q.symm (WithLp.toLp 2 ((Q w₀).fst, A (Q w₀).fst)) + ((Q w₀).snd - A (Q w₀).fst) • e := by
      calc w₀ = Q.symm (WithLp.toLp 2 ((Q w₀).fst, (Q w₀).snd)) := (section5C_decomp Q w₀).symm
        _ = Q.symm (WithLp.toLp 2 ((Q w₀).fst, 0)) + (Q w₀).snd • e := section5F_split Q _ _
        _ = (Q.symm (WithLp.toLp 2 ((Q w₀).fst, 0)) + A (Q w₀).fst • e) +
            ((Q w₀).snd - A (Q w₀).fst) • e := by rw [add_assoc, ← add_smul, add_sub_cancel]
        _ = _ := by rw [section5F_split Q (Q w₀).fst (A (Q w₀).fst)]
    have h3 : ℓ w₀ = ((Q w₀).snd - A (Q w₀).fst) * ℓ e := by
      conv_lhs => rw [h2]
      rw [map_add, hℓT, map_smul, smul_eq_mul, zero_add]
    intro hz
    rw [hz, mul_zero, h1] at h3
    exact one_ne_zero h3
  -- the derivative in direction `e` keeps the sign of `ℓ e` near `0`
  have hc : 0 < |ℓ e| := abs_pos.2 hℓe
  have hcont : ContinuousAt (fderiv ℝ f) 0 :=
    ((hfC.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hρ'ex := Metric.continuousAt_iff.1 hcont (|ℓ e| / 2) (half_pos hc)
  obtain ⟨ρ', hρ'pos, hρ'⟩ := hρ'ex
  set ρ := min ρ' r₀ with hρ
  have hρpos : 0 < ρ := lt_min hρ'pos hr₀
  have hρr : ρ ≤ r₀ := min_le_right _ _
  have hDFd : ∀ z, ‖z‖ < ρ →
      HasFDerivAt F (section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) z :=
    fun z hz => section5CPhi_hasFDerivAt Q₀ hfC ((hfst z).trans_lt (lt_of_lt_of_le hz hρr))
  have hDFe : ∀ z, ‖z‖ < ρ →
      |(section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) e - ℓ e| ≤ |ℓ e| / 2 := by
    intro z hz
    have hy : dist (Q₀ z).fst 0 < ρ' := by
      rw [dist_zero_right]; exact lt_of_le_of_lt (hfst z) (lt_of_lt_of_le hz (min_le_left _ _))
    have h1 := hρ' hy
    have e1 : (section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) e - ℓ e =
        -((fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0) (section5CFst Q₀ e)) := by
      simp only [hℓ, sub_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply]
      ring
    rw [e1, abs_neg, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0) (section5CFst Q₀ e)‖
        ≤ ‖fderiv ℝ f (Q₀ z).fst - fderiv ℝ f 0‖ * ‖section5CFst Q₀ e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|ℓ e| / 2) * 1 := by
          apply mul_le_mul (by rw [← dist_eq_norm]; exact h1.le) _ (norm_nonneg _) (by positivity)
          rw [section5CFst_apply, ← he1]; exact hfst e
      _ = |ℓ e| / 2 := mul_one _
  have hσ₁ex : ∃ σ₁ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧ σ₁ * ℓ e = |ℓ e| := by
    rcases le_or_gt 0 (ℓ e) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  obtain ⟨σ₁, hσ₁, hσ₁ℓ⟩ := hσ₁ex
  have hσ₁abs : |σ₁| = 1 := by rcases hσ₁ with rfl | rfl <;> simp
  have hvert : ∀ z, ‖z‖ < ρ →
      |ℓ e| / 2 ≤ σ₁ * (section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) e := by
    intro z hz
    have h1 := hDFe z hz
    have h2 : |σ₁ * ((section5CSnd Q₀ - (fderiv ℝ f (Q₀ z).fst).comp (section5CFst Q₀)) e - ℓ e)| ≤
        |ℓ e| / 2 := by rw [abs_mul, hσ₁abs, one_mul]; exact h1
    have h3 := (abs_le.1 h2).1
    rw [mul_sub, hσ₁ℓ] at h3
    linarith
  -- monotonicity along vertical lines
  have hline : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < ρ / 2 →
      ∀ s₁ ∈ Set.Ioo (-(ρ / 2)) (ρ / 2), ∀ s₂ ∈ Set.Ioo (-(ρ / 2)) (ρ / 2), s₁ ≤ s₂ →
      |ℓ e| / 2 * (s₂ - s₁) ≤ σ₁ * (F (x + s₂ • e) - F (x + s₁ • e)) := by
    intro x hx
    have hxs : ∀ s ∈ Set.Ioo (-(ρ / 2)) (ρ / 2), ‖x + s • e‖ < ρ := by
      intro s hs
      have : ‖s • e‖ < ρ / 2 := by
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs]; exact abs_lt.2 hs
      calc ‖x + s • e‖ ≤ ‖x‖ + ‖s • e‖ := norm_add_le _ _
        _ < ρ := by linarith
    refine section5F_line_mono (ϕ := fun s => F (x + s • e))
      (ϕ' := fun s => (section5CSnd Q₀ - (fderiv ℝ f (Q₀ (x + s • e)).fst).comp (section5CFst Q₀)) e)
      hσ₁ ?_ ?_
    · intro s hs
      have hl : HasDerivAt (fun s : ℝ => x + s • e) e s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_add x
      exact (hDFd _ (hxs s hs)).comp_hasDerivAt s hl
    · intro s hs
      exact hvert _ (hxs s hs)
  have hmemF : ∀ z, ‖z‖ < ρ → 0 < F z → z ∈ D := fun z hz hFz =>
    (section5C_mem_iff Q₀ hchart ((hfst z).trans_lt (lt_of_lt_of_le hz hρr))
      ((hsnd z).trans_lt (lt_of_lt_of_le hz hρr))).2 hFz
  have hup : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < ρ / 2 → F x = 0 →
      ∀ s, 0 < s → s < ρ / 2 → x + (s * σ₁) • e ∈ D := by
    intro x hx hFx s hs hs'
    have hmem0 : (0 : ℝ) ∈ Set.Ioo (-(ρ / 2)) (ρ / 2) := ⟨by linarith, by linarith⟩
    have hFx' : F (x + (0 : ℝ) • e) = 0 := by rw [zero_smul, add_zero]; exact hFx
    have hpos : 0 < F (x + (s * σ₁) • e) := by
      rcases hσ₁ with rfl | rfl
      · have := hline x hx 0 hmem0 s ⟨by linarith, hs'⟩ hs.le
        rw [hFx'] at this
        rw [mul_one]
        nlinarith
      · have := hline x hx (-s) ⟨by linarith, by linarith⟩ 0 hmem0 (by linarith)
        rw [hFx'] at this
        rw [mul_neg_one, neg_smul, ← sub_eq_add_neg, sub_eq_add_neg, ← neg_smul]
        nlinarith
    have hnorm : ‖x + (s * σ₁) • e‖ < ρ := by
      have : ‖(s * σ₁) • e‖ = s := by
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_mul, hσ₁abs, mul_one, abs_of_pos hs]
      calc ‖x + (s * σ₁) • e‖ ≤ ‖x‖ + ‖(s * σ₁) • e‖ := norm_add_le _ _
        _ < ρ := by linarith
    exact hmemF _ hnorm hpos
  -- the sign is `σ`
  have hF00 : F 0 = 0 := by
    have h := hfr.self_of_nhds
    rw [h0] at h
    exact hzeroF 0 (by simpa using hr₀) h
  have hσeq : σ₁ = σ := by
    by_contra hne
    have hneg : σ₁ = -σ := by
      rcases hσ with rfl | rfl <;> rcases hσ₁ with rfl | rfl <;> first | exact absurd rfl hne | norm_num
    have hev2 := hout.and (Ioo_mem_nhdsGT (half_pos hρpos))
    have hsex := hev2.exists
    obtain ⟨s, hs1, hs2⟩ := hsex
    have hin := hup 0 (by simpa using half_pos hρpos) hF00 s hs2.1 hs2.2
    rw [zero_add, hneg, mul_neg, neg_smul] at hin
    exact hs1 hin
  have hτev : ∀ᶠ τ in 𝓝 τ₀, ‖c₀ + Q.symm (WithLp.toLp 2 (τ, k τ))‖ < ρ / 2 ∧
      F (c₀ + Q.symm (WithLp.toLp 2 (τ, k τ))) = 0 := by
    filter_upwards [hsmall (ρ / 2) (half_pos hρpos), hfr] with τ h1 h2
    exact ⟨h1, hzeroF _ (by linarith) h2⟩
  have hsev : ∀ᶠ s in 𝓝 (0 : ℝ), s < ρ / 2 := Iio_mem_nhds (half_pos hρpos)
  filter_upwards [(continuous_snd.tendsto ((0 : ℝ), τ₀)).eventually hτev,
    (continuous_fst.tendsto ((0 : ℝ), τ₀)).eventually hsev] with z hz1 hz2 hz3
  rw [← hσeq]
  exact hup _ hz1.1 hz1.2 z.1 hz3 hz2

end PaperFormalization.Internal

end
