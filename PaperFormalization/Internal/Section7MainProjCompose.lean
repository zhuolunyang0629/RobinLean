module

public import PaperFormalization.Internal.Section7MainProjStatements2
public import PaperFormalization.Internal.Section7MainProjComposeAux
public import PaperFormalization.Internal.Section7MainProjComposeVW
public import PaperFormalization.Internal.Section7MainProjComposeG
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjTest
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection: composition

`t7_proj_compose_statement`: part 1 (`t7_proj_identity_statement`) and the three part-2 contracts give
`t7_first_mode_statement`, with `K₀ = (n+4)/c²`, `c₀ = c²`, `c² = ∫ ξ₁² dP`, `V₁ = W/c²`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_compose : t7_proj_compose_statement := by
  intro hP1 hQ1 hQ2 hQ3 n hn
  obtain ⟨hc2pos, hc2le, hmean0, hmom⟩ := hQ2 n hn
  obtain ⟨hVreg, hFreg, hGreg⟩ := hQ3 n hn
  have := section7_proj_isProb n hn
  have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
  generalize hc2def : (∫ ξ, ξ (t7j1 n hn) ^ 2 ∂(t7pP n hn)) = c2 at hc2pos hc2le hmom
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨((n : ℝ) + 4) / c2, c2, ?_, hc2pos, ?_⟩
  · rw [le_div_iff₀ hc2pos]
    linarith
  intro ε γ C β κ s b V hε hγ hpkg
  obtain ⟨-, hC, hβ, hβ1, hVc, hVb, ⟨vb, F, G, hvV, hred, hFG⟩, hsign⟩ := hpkg
  obtain ⟨F', G', hF'm, hG'm, hred', hbd⟩ := hQ1 n hn ε γ C β hε hγ s vb F G hred hC hFG
  obtain ⟨hWcont, hVm⟩ := hVreg V hVc
  obtain ⟨haM, hfM⟩ := hFreg F' hF'm
  have hgM := hGreg G' hG'm
  have hγi : 0 < γ⁻¹ := inv_pos.mpr hγ
  have hMb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      ‖F' t‖ ≤ C * (ε + 1) + C + γ⁻¹ * ‖s‖ ∧ |G' t| ≤ C * (ε + 1) + C + γ⁻¹ * ‖s‖ := by
    intro t ht
    have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
    obtain ⟨h1, h2⟩ := hbd t ht
    have hp : ‖t‖ ^ (1 + β) ≤ 1 := Real.rpow_le_one (norm_nonneg _) ht1.le (by linarith)
    have hsq : ‖t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg t]
    have hF1 : C * ‖t‖ * (ε + ‖t‖ ^ 2) ≤ C * (ε + 1) := by
      have h3 : ‖t‖ * (ε + ‖t‖ ^ 2) ≤ 1 * (ε + 1) :=
        mul_le_mul ht1.le (by linarith) (by positivity) zero_le_one
      calc C * ‖t‖ * (ε + ‖t‖ ^ 2) = C * (‖t‖ * (ε + ‖t‖ ^ 2)) := by ring
        _ ≤ C * (1 * (ε + 1)) := mul_le_mul_of_nonneg_left h3 hC
        _ = C * (ε + 1) := by ring
    have hin : |γ⁻¹ * inner ℝ s t| ≤ γ⁻¹ * ‖s‖ := by
      rw [abs_mul, abs_of_pos hγi]
      have h4 := abs_real_inner_le_norm s t
      have h5 : ‖s‖ * ‖t‖ ≤ ‖s‖ := by nlinarith [norm_nonneg s, norm_nonneg t]
      exact mul_le_mul_of_nonneg_left (h4.trans h5) hγi.le
    have hsn : 0 ≤ γ⁻¹ * ‖s‖ := mul_nonneg hγi.le (norm_nonneg _)
    constructor
    · linarith
    · have h6 : |G' t| ≤ |G' t + γ⁻¹ * inner ℝ s t| + |γ⁻¹ * inner ℝ s t| := by
        have e : G' t = (G' t + γ⁻¹ * inner ℝ s t) + -(γ⁻¹ * inner ℝ s t) := by ring
        calc |G' t| = |(G' t + γ⁻¹ * inner ℝ s t) + -(γ⁻¹ * inner ℝ s t)| := by rw [← e]
          _ ≤ |G' t + γ⁻¹ * inner ℝ s t| + |-(γ⁻¹ * inner ℝ s t)| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have h7 : C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β) ≤ C * (ε + 1) + C := by
        have := mul_le_mul_of_nonneg_left hsq hC
        have := mul_le_mul_of_nonneg_left hp hC
        nlinarith
      linarith
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 →
      r • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
    intro r hr θ hθ
    rw [mem_ball_zero_iff, section7_proj_norm_smul_sphere r hr.1 θ hθ]
    exact hr.2
  have hj1 : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 → |θ (t7j1 n hn)| ≤ 1 := by
    intro θ hθ
    have h2 := section7_proj_coord_abs_le (t7j1 n hn) θ
    rwa [hθ] at h2
  have hbW : ∀ r ∈ Ioo (0 : ℝ) 1, |t7p_mode n hn V r| ≤ C := by
    intro r hr
    refine section7_proj_sphere_abs_le n hn (fun θ => V (r • θ) * θ (t7j1 n hn)) C ?_
    intro θ hθ
    rw [abs_mul]
    calc |V (r • θ)| * |θ (t7j1 n hn)| ≤ C * 1 :=
          mul_le_mul (hVb _ (hin r hr θ hθ)) (hj1 θ hθ) (abs_nonneg _) hC
      _ = C := mul_one C
  have hFr : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 →
      ‖F' (r • θ)‖ ≤ C * r * (ε + r ^ 2) := by
    intro r hr θ hθ
    have := (hbd _ (hin r hr θ hθ)).1
    rwa [section7_proj_norm_smul_sphere r hr.1 θ hθ] at this
  have hba : ∀ r ∈ Ioo (0 : ℝ) 1, |t7p_modeRad n hn F' r| ≤ C * r * (ε + r ^ 2) := by
    intro r hr
    refine section7_proj_sphere_abs_le n hn
      (fun θ => inner ℝ θ (F' (r • θ)) * θ (t7j1 n hn)) _ ?_
    intro θ hθ
    rw [abs_mul]
    have h1 := abs_real_inner_le_norm θ (F' (r • θ))
    rw [hθ, one_mul] at h1
    calc |inner ℝ θ (F' (r • θ))| * |θ (t7j1 n hn)| ≤ ‖F' (r • θ)‖ * 1 :=
          mul_le_mul h1 (hj1 θ hθ) (abs_nonneg _) (norm_nonneg _)
      _ ≤ C * r * (ε + r ^ 2) := by linarith [hFr r hr θ hθ]
  have hbf : ∀ r ∈ Ioo (0 : ℝ) 1, |t7p_meanFst n hn F' r| ≤ C * r * (ε + r ^ 2) := by
    intro r hr
    refine section7_proj_sphere_abs_le n hn (fun θ => F' (r • θ) (t7j1 n hn)) _ ?_
    intro θ hθ
    exact (section7_proj_coord_abs_le (t7j1 n hn) (F' (r • θ))).trans (hFr r hr θ hθ)
  have hbg := section7_proj_compose_g n hn ε γ C β c2 _ s G' hG'm hγ hC hmom
    (fun t ht => (hbd t ht).2) (fun t ht => (hMb t ht).2)
  refine ⟨fun r => t7p_mode n hn V r / c2, fun r => t7p_modeRad n hn F' r / (c2 * (ε + r ^ 2)),
    fun r => (deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r *
        (t7p_modeRad n hn F' r / (c2 * (ε + r ^ 2))) +
        s (t7j1 n hn) / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2)) +
        r ^ (n - 2) * ((t7p_modeRad n hn F' r - t7p_meanFst n hn F' r) / r +
          t7p_mode n hn G' r) / c2) / (r ^ (n - 2) * (ε + r ^ 2)), ?_, ?_, ?_⟩
  · unfold t7_radial_vw
    dsimp only
    refine ⟨hWcont.div_const c2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [t7p_mode, zero_smul]
      rw [integral_const_mul, hmean0, mul_zero, zero_div]
    · intro r hr
      exact section7_proj_vw_bounds n hn ε γ c2 C β (s (t7j1 n hn)) r _ _ _ _ hε hγ hc2pos hC hr.1
        (hbW r hr) (hba r hr) (hbf r hr) (hbg r hr)
    · exact (haM.aemeasurable.div
        (by fun_prop : Measurable fun r : ℝ => c2 * (ε + r ^ 2)).aemeasurable).aestronglyMeasurable
    · have hd : Measurable (deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2))) := measurable_deriv _
      refine ((((hd.aemeasurable.mul (haM.aemeasurable.div
        (by fun_prop : Measurable fun r : ℝ => c2 * (ε + r ^ 2)).aemeasurable)).add ?_).add ?_).div
          ?_).aestronglyMeasurable
      · exact (by fun_prop : Measurable fun r : ℝ =>
          s (t7j1 n hn) / γ * (r ^ (n - 2) * (ε + r ^ 2)) * (r / (ε + r ^ 2))).aemeasurable
      · exact ((by fun_prop : Measurable fun r : ℝ => r ^ (n - 2)).aemeasurable.mul
          (((haM.aemeasurable.sub hfM.aemeasurable).div measurable_id.aemeasurable).add
            hgM.aemeasurable)).div_const c2
      · exact (by fun_prop : Measurable fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)).aemeasurable
    · intro ψ hψ hψc hψs
      have h1 := hP1 n hn ε γ hε hγ vb F' G' V _ hred' hvV hVc hF'm hG'm hMb ψ hψ hψc hψs
      refine section7_proj_vw_identity_core (t7p_mode n hn V) _ _ _ c2 hc2pos.ne' h1 ?_
      intro r hr
      exact section7_proj_vw_point n ε γ c2 (s (t7j1 n hn)) r _ _ _ _ _ _ hε hγ hc2pos hr.1
  · intro hb r hr
    have h := section7_proj_link n hn κ c2 b V C hVb hsign hc2def hmom r hr (hVm r hr)
    rw [le_div_iff₀ hc2pos]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hb) hc2pos.le) hr.1.le]
  · intro r hr
    obtain ⟨t, ht, h⟩ := section7_proj_extract n hn V hVc r hr
    refine ⟨t, ht, ?_⟩
    have e : c2 * |t7p_mode n hn V r / c2| = |t7p_mode n hn V r| := by
      rw [abs_div, abs_of_pos hc2pos]
      field_simp
    rw [e]
    exact h

end PaperFormalization.Internal

end
