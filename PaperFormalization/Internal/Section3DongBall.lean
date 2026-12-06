module

public import PaperFormalization.Internal.Section3Dong27Statement
public import PaperFormalization.Internal.Section3DongBallStatement
public import PaperFormalization.Internal.Section3DongBallUnit
public import PaperFormalization.Internal.WeakGradientBasic

/-! # Dong Corollary 2.7 on balls

`section3_dong_ball` proves `section3_dong_ball_statement` from the Dong proposition
`section3_dong27_laminate_statement`, taken as an explicit premise: translate, rotate by
`T = P⁻¹ ∘ split` and dilate by `ρ` onto the unit ball, apply Dong there with `ν_D = min ν K⁻¹`,
`M_A = (d + 1) K`, `M_B = K`, and transfer the conclusion back. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-- The Dong proposition on balls `B(z₀, ρ)`, `ρ₀ ≤ ρ ≤ 1`, with laminate direction
`(P ·).snd`, conditional on the Dong premise. -/
theorem section3_dong_ball (hDong27 : section3_dong27_laminate_statement) :
    section3_dong_ball_statement := by
  intro n hn β hβ₀ hβ₁ ν K ρ₀ hν hK hρ₀ hρ₀₁
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have hνD : 0 < min ν K⁻¹ := lt_min hν (inv_pos.mpr hK)
  obtain ⟨N, hN, hD⟩ := hDong27 d β hβ₀ hβ₁ (min ν K⁻¹) K hνD hK
    (Real.toNNReal (((d + 1 : ℕ) : ℝ) * K)) (Real.toNNReal K)
  have hρ₀inv : 1 ≤ ρ₀⁻¹ := (one_le_inv₀ hρ₀).mpr hρ₀₁
  refine ⟨N * (ρ₀⁻¹ ^ (d + 1) * ρ₀⁻¹ ^ 2), by positivity, ?_⟩
  intro P z₀ ρ hρ₀ρ hρ1 U hU A B b F c f w Dw MF MF' Mf
  dsimp only
  intro hAm hBm hbm hcm hFm hfm hAbd hBbd hAhol hFbd hFhol hwg hw hDw heq
  have hρ : 0 < ρ := hρ₀.trans_le hρ₀ρ
  obtain ⟨hut, hGu, hwg1⟩ :=
    section3_dong_ball_pullback_h1 (section3DongBallRotation P) z₀ hρ U hU w Dw hw hDw hwg
  let W1 : TopologicalSpace.Opens (𝔼 (d + 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let u : ↥(Sobolev.h1_subspace W1) := ⟨WithLp.toLp 2 (hut.toLp _, hGu.toLp _),
    (has_weak_gradient_on_congr_ae hut.coeFn_toLp.symm hGu.coeFn_toLp.symm).1 hwg1⟩
  have hufst : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      (u.val.fst : 𝔼 (d + 1) → ℝ) y =
        w (section3DongBallChart (section3DongBallRotation P) z₀ ρ y) := hut.coeFn_toLp
  have husnd : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      (u.val.snd : 𝔼 (d + 1) → 𝔼 (d + 1)) y = ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)) := hGu.coeFn_toLp
  have hMF : 0 ≤ MF := (norm_nonneg _).trans (hFbd z₀ (Metric.mem_ball_self hρ)).1
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hFbd z₀ (Metric.mem_ball_self hρ)).2
  have hMF' : 0 ≤ MF' := section3_dong_ball_holder_const_nonneg hd β P z₀ hρ F MF' hFhol
  have hgsup := section3DongBallVecOf_sup P z₀ hρ hρ1 (fun x hx => (hFbd x hx).1)
  have hghol := section3DongBallVecOf_holder P z₀ β hρ hρ1 hMF' hFhol
  have hfsup := section3DongBallScalOf_sup P z₀ hρ hρ1 (fun x hx => (hFbd x hx).2)
  have hR4 : eLpNorm (u.val.fst : 𝔼 (d + 1) → ℝ) 2 (volume.restrict (W1 : Set (𝔼 (d + 1)))) ≤
      ENNReal.ofReal (ρ₀⁻¹ ^ (d + 1) * (eLpNorm w 2 (volume.restrict (Metric.ball z₀ ρ))).toReal) := by
    exact (eLpNorm_congr_ae hufst).trans_le
      (section3_dong_ball_eLpNorm_pullback_le _ z₀ hρ₀ hρ₀ρ hρ1 w hw)
  have hκ1 : 1 ≤ ρ₀⁻¹ ^ (d + 1) := one_le_pow₀ hρ₀inv
  have hRw0 : 0 ≤ (eLpNorm w 2 (volume.restrict (Metric.ball z₀ ρ))).toReal := ENNReal.toReal_nonneg
  generalize ρ₀⁻¹ ^ (d + 1) = κ at hκ1 hR4 ⊢
  generalize (eLpNorm w 2 (volume.restrict (Metric.ball z₀ ρ))).toReal = Rw at hRw0 hR4 ⊢
  have hR0 : 0 ≤ MF + MF' + Mf + Rw := add_nonneg (add_nonneg (add_nonneg hMF hMF') hMf) hRw0
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have hsumR : ENNReal.ofReal MF + ENNReal.ofReal MF' + ENNReal.ofReal Mf +
      ENNReal.ofReal (κ * Rw) ≤ ENNReal.ofReal (κ * (MF + MF' + Mf + Rw)) := by
    rw [← ENNReal.ofReal_add hMF hMF', ← ENNReal.ofReal_add (add_nonneg hMF hMF') hMf,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hMF hMF') hMf)
        (mul_nonneg hκ0 hRw0)]
    apply ENNReal.ofReal_le_ofReal
    calc MF + MF' + Mf + κ * Rw ≤ κ * (MF + MF' + Mf) + κ * Rw :=
          add_le_add (le_mul_of_one_le_left (add_nonneg (add_nonneg hMF hMF') hMf) hκ1) le_rfl
      _ = κ * (MF + MF' + Mf + Rw) := by ring
  obtain ⟨G, V, hGae, hVae, hbound⟩ := hD W1 rfl (section3DongBallMatOf P z₀ ρ A)
    (section3DongBallVecOf P z₀ ρ B) (section3DongBallVecOf P z₀ ρ b)
    (section3DongBallVecOf P z₀ ρ F) (section3DongBallScalOf P z₀ ρ c)
    (section3DongBallScalOf P z₀ ρ f) u
    (section3DongBallMatOf_aesm P z₀ hρ hAm) (section3DongBallVecOf_aesm P z₀ hρ hBm)
    (section3DongBallVecOf_aesm P z₀ hρ hbm) (section3DongBallScalOf_aesm P z₀ hρ hcm)
    (section3DongBallVecOf_aesm P z₀ hρ hFm) (section3DongBallScalOf_aesm P z₀ hρ hfm)
    (section3DongBallMatOf_bounds P z₀ hρ hν hK hAbd)
    (fun y hy => ⟨fun α =>
      ⟨section3DongBallVecOf_abs_le P z₀ hρ hρ1 (fun x hx => (hBbd x hx).1) y hy α,
        section3DongBallVecOf_abs_le P z₀ hρ hρ1 (fun x hx => (hBbd x hx).2.1) y hy α⟩,
      section3DongBallScalOf_abs_le P z₀ hρ hρ1 (fun x hx => (hBbd x hx).2.2) y hy⟩)
    (section3DongBallMatOf_holder P z₀ β hρ hρ1 (fun x hx y hy h => (hAhol x hx y hy h).1))
    (section3DongBallVecOf_holder P z₀ β hρ hρ1 hK.le (fun x hx y hy h => (hAhol x hx y hy h).2))
    ((add_le_add hgsup hghol).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
    (memLp_top_of_bound (section3DongBallScalOf_aesm P z₀ hρ hfm) Mf
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y hy => by
        rw [Real.norm_eq_abs]
        exact section3DongBallScalOf_abs_le P z₀ hρ hρ1 (fun x hx => (hFbd x hx).2) y hy)).eLpNorm_lt_top
    (section3_dong_ball_unit_equation P z₀ hρ A B b F Dw c f w heq _ _ hufst husnd)
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left
    ((add_le_add (add_le_add (add_le_add hgsup hghol) hfsup) hR4).trans hsumR) zero_le)
  rw [← ENNReal.ofReal_mul hN.le] at hbound'
  obtain ⟨Gr, V', h1, h2, h3, h4⟩ := section3_dong_ball_finish P z₀ β hβ₀ hβ₁ hρ₀ hρ₀ρ hρ1 A B F Dw
    w _ _ hufst husnd G V _ (mul_nonneg hN.le (mul_nonneg hκ0 hR0)) hGae hVae hbound'
  refine ⟨Gr, V', h1, h2, fun x hx => (h3 x hx).trans_eq (by ring), fun x hx y hy => ?_⟩
  obtain ⟨h5, h6⟩ := h4 x hx y hy
  exact ⟨h5.trans_eq (by ring), h6.trans_eq (by ring)⟩

end PaperFormalization.Internal

end
