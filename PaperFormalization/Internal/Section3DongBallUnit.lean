module

public import PaperFormalization.Internal.Section3DongBallData
public import PaperFormalization.Internal.Section3DongBallPullback

/-! # Dong's weak identity on the unit ball and the finishing step

Section 3 Dong ball transport, helper: the pulled-back weak identity in exactly the form of the Dong
proposition, and the conversion of Dong's unit-ball conclusion into the ball-form conclusion. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

section Finish

variable {d : ℕ} (P : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 (d + 1 - 1) × ℝ)) (z₀ : 𝔼 (d + 1)) {ρ : ℝ}

/-- The Dong ball weak identity on `B(z₀, ρ)` gives Dong's weak identity on the unit ball for the
pulled-back coefficients and any a.e. representatives `(uf, ug)` of the pulled-back H¹ pair. -/
theorem section3_dong_ball_unit_equation (hρ : 0 < ρ)
    (A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))) (B b F Dw : 𝔼 (d + 1) → 𝔼 (d + 1))
    (c f w : 𝔼 (d + 1) → ℝ)
    (heq : ∀ ψ : 𝔼 (d + 1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball z₀ ρ →
      ∫ x in Metric.ball z₀ ρ, (fderiv ℝ ψ x) (A x (Dw x) + w x • B x - F x) =
        ∫ x in Metric.ball z₀ ρ, (inner ℝ (b x) (Dw x) + c x * w x - f x) * ψ x)
    (uf : 𝔼 (d + 1) → ℝ) (ug : 𝔼 (d + 1) → 𝔼 (d + 1))
    (hufst : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      uf y = w (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))
    (husnd : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      ug y = ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)))
    (ψ : 𝔼 (d + 1) → ℝ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball 0 1) :
    ∫ y in Metric.ball (0 : 𝔼 (d + 1)) 1, (fderiv ℝ ψ y)
        ((WithLp.toLp 2 (fun α : Fin (d + 1) => ∑ j : Fin (d + 1),
          section3DongBallMatOf P z₀ ρ A y (α, j) * ug y j) : 𝔼 (d + 1)) +
          uf y • section3DongBallVecOf P z₀ ρ B y - section3DongBallVecOf P z₀ ρ F y) =
      ∫ y in Metric.ball (0 : 𝔼 (d + 1)) 1,
        ((∑ α : Fin (d + 1), section3DongBallVecOf P z₀ ρ b y α * ug y α) +
          section3DongBallScalOf P z₀ ρ c y * uf y - section3DongBallScalOf P z₀ ρ f y) * ψ y := by
  have hres := section3_dong_ball_rescaled_equation (section3DongBallRotation P) z₀ hρ
    (fun x => A x (Dw x) + w x • B x - F x)
    (fun x => inner ℝ (b x) (Dw x) + c x * w x - f x) heq ψ hψ hψc hψs
  refine Eq.trans ?_ (hres.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hufst, husnd] with y h1 h2
    rw [h1, h2]
    exact congrArg _ (section3DongBall_flux P z₀ A B F Dw w y)
  · refine integral_congr_ae ?_
    filter_upwards [hufst, husnd] with y h1 h2
    rw [h1, h2]
    exact congrArg (· * ψ y) (section3DongBall_rhs P z₀ b Dw c f w y).symm

/-- Dong's unit-ball conclusion (with an explicit right side `M`) for the pulled-back problem gives
the ball-form conclusion on `B(z₀, ρ/2)` with constant `ρ₀⁻² M`. -/
theorem section3_dong_ball_finish (β : NNReal) (hβ₀ : 0 < β) (hβ₁ : β < 1) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : 𝔼 (d + 1) → (𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1))) (B F Dw : 𝔼 (d + 1) → 𝔼 (d + 1))
    (w uf : 𝔼 (d + 1) → ℝ) (ug : 𝔼 (d + 1) → 𝔼 (d + 1))
    (hufst : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      uf y = w (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))
    (husnd : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) 1)),
      ug y = ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)))
    (G : 𝔼 (d + 1) → 𝔼 (d + 1)) (V : 𝔼 (d + 1) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hGae : G =ᵐ[volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))] ug)
    (hVae : V =ᵐ[volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))] fun x =>
      ((WithLp.toLp 2 (fun α : Fin (d + 1) => ∑ j : Fin (d + 1),
          section3DongBallMatOf P z₀ ρ A x (α, j) * ug x j) : 𝔼 (d + 1)) +
        uf x • section3DongBallVecOf P z₀ ρ B x - section3DongBallVecOf P z₀ ρ F x) (Fin.last d))
    (hbound : (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2)), ENNReal.ofReal ‖G x‖) +
      (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2)), ⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2)),
        ⨆ (_ : x ≠ y), ENNReal.ofReal
          (‖((fun v : 𝔼 (d + 1) => (WithLp.toLp 2 (fun i : Fin d => v i.castSucc) : 𝔼 d)) ∘ G) x -
            ((fun v : 𝔼 (d + 1) => (WithLp.toLp 2 (fun i : Fin d => v i.castSucc) : 𝔼 d)) ∘ G) y‖ /
              dist (x : 𝔼 (d + 1)) (y : 𝔼 (d + 1)) ^ (β : ℝ))) +
      (⨆ x : (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2)), ⨆ y : (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2)),
        ⨆ (_ : x ≠ y), ENNReal.ofReal
          (‖V x - V y‖ / dist (x : 𝔼 (d + 1)) (y : 𝔼 (d + 1)) ^ (β : ℝ))) ≤ ENNReal.ofReal M) :
    ∃ (Gr : 𝔼 (d + 1) → 𝔼 (d + 1)) (V' : 𝔼 (d + 1) → ℝ),
      Gr =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))] Dw ∧
      V' =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))]
        (fun x => (P (A x (Dw x) + w x • B x - F x)).snd) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ‖Gr x‖ ≤ ρ₀⁻¹ ^ 2 * M) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ∀ y ∈ Metric.ball z₀ (ρ / 2),
        ‖(P (Gr x)).fst - (P (Gr y)).fst‖ ≤ ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ) ∧
        |V' x - V' y| ≤ ρ₀⁻¹ ^ 2 * M * dist x y ^ (β : ℝ)) := by
  have hGb := section3_dong_ball_le_of_pointSup_le (le_self_add.trans (le_self_add.trans hbound)) hM
  have hHb := section3_dong_ball_le_of_holder_le β (le_add_self.trans (le_self_add.trans hbound))
    hM hβ₀
  have hVb := section3_dong_ball_le_of_holder_le β (le_add_self.trans hbound) hM hβ₀
  simp only [Function.comp_apply] at hHb
  have hsub := Metric.ball_subset_ball (x := (0 : 𝔼 (d + 1))) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hGae' : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))),
      G y = ρ • (section3DongBallRotation P).symm
        (Dw (section3DongBallChart (section3DongBallRotation P) z₀ ρ y)) := by
    filter_upwards [hGae, ae_restrict_of_ae_restrict_of_subset hsub husnd] with y h1 h2
    rw [h1, h2]
  have hVae' : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : 𝔼 (d + 1)) (1 / 2))),
      V y = (ρ • (section3DongBallRotation P).symm ((fun x => A x (Dw x) + w x • B x - F x)
        (section3DongBallChart (section3DongBallRotation P) z₀ ρ y))) (Fin.last d) := by
    filter_upwards [hVae, ae_restrict_of_ae_restrict_of_subset hsub husnd,
      ae_restrict_of_ae_restrict_of_subset hsub hufst] with y h1 h2 h3
    rw [h1, h2, h3, section3DongBall_flux P z₀ A B F Dw w y]
  exact section3_dong_ball_transfer β hβ₁ P z₀ hρ₀ hρ₀ρ hρ1 Dw
    (fun x => A x (Dw x) + w x • B x - F x) G V M hM hGae' hVae' hGb hHb hVb

end Finish

end PaperFormalization.Internal

end
