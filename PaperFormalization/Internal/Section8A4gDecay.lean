module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5UHPatchDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 8, patch L² decay around the centre value

Variable analogue of `section5_tg_patch_decay`: the crude weighted estimate (as a hypothesis) in place of
`section5_reduced_data_bounds`; Proposition 5.1 (third clause, `a₀ = min(α₀(μγ̄), 1)`, nonresonant `σ'`) with the fixed
reduced coefficient `γ̄ = 2/(Γ₀(0)⁻¹ + Γ₁(0)⁻¹)` ⇒ pointed sphere decay of the vertical average `b` around
`c₀ = b(0)`; this gives the averaged L² bound of `V − c₀` on the doubled patches of the centres `|ξ| < R/16`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

theorem section8_a4g_patch_decay (hT51 : section5_reduced_decay_statement)
    (hSW : s8_crude_weighted_statement)
    (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ)
    (σ' : ℝ≥0) (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hσ'θ : σ' ≤ θ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hpa : 1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) ≠
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1)
    (hpδ : δ₀ ≤ |1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) -
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1|)
    (β : ℝ≥0) (hβeq : (β : ℝ) = min (min ((-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1) (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ)))
    (Kg : ℝ) (hKg1 : 1 ≤ Kg) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧
    ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
    ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
    Section3.section3_graph_geometry R c₁ (1 + M 0 + M 1) (fun i => (h i).val) →
    (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
    section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
    ∀ (a : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R →
    ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
      (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
    s8FaceBonding R γ₀ Λ Γ →
    γ = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) →
    s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ Kg * K * ‖t‖ ^ (θ : ℝ)) →
    (∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))) →
    ∃ c₀ : ℝ, |c₀| ≤ K ∧
    ∀ x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 16),
      section3AverageL2 (section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) (fun x => V x - c₀) ≤
        ENNReal.ofReal (Q₀ * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ)) := by
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  obtain ⟨CA, hCA, hA3⟩ := hSW n hn γ₀ Λ μ R σ θ σ' M hμ hR hσ hσ1 hγ₀
    hσ'0 hσ'σ hσ'θ hM
  have hR2 : (0 : ℝ) < R / 2 := by positivity
  obtain ⟨CT, hCT, hT⟩ := hT51 n hn hd (R / 2) hR2 (σ' : ℝ) (1 / 2) 1 δ₀
    (by exact_mod_cast hσ'0) (by norm_num) (by norm_num) one_pos hδ₀
  obtain ⟨C5, hC5, hA5⟩ := section5_patch_l2_from_sphere_decay n hd R c₁ (1 + M 0 + M 1) hR hc₁
    hc₂
  have hKg0 : 0 ≤ Kg := by linarith
  refine ⟨C5 * (CT * (2 * CA * Kg + 2) * max 1 μ⁻¹ + Kg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R),
    by positivity, ?_⟩
  intro ε hε hεR4 hεR16 h hgeom hnorm hquad a Q W hb hl hW Γ g u V K hK hbond hγeq hsol hV hVu hVbd hgpt hgrad
  have hβσ' : (β : ℝ) ≤ σ' := by
    rw [hβeq]; exact (min_le_right _ _).trans (le_of_eq (by ring))
  have hβθ : (β : ℝ) ≤ θ := hβσ'.trans (by exact_mod_cast hσ'θ)
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hβ1 : (β : ℝ) ≤ 1 := hβθ.trans hθ1'
  have hβ0 : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hβ1' : β ≤ 1 := by exact_mod_cast hβ1
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R) := by
    rw [← hW]; exact hV.continuousOn
  have hVbdW : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R, |V x| ≤ K := by
    intro x hx; rw [← hW] at hx; exact hVbd x hx
  have hKgK : 0 ≤ Kg * K := mul_nonneg hKg0 hK
  -- the reduced problem and Proposition 5.1
  have hsw := hA3 ε hε c₁ (1 + M 0 + M 1) hc₁ hc₂ h hgeom
    hnorm hquad a Q W hb hl hW Γ g u V (Kg * K) hKgK hbond hsol hV hVu
    (fun x hx => (hVbd x hx).trans (le_mul_of_one_le_left hK hKg1)) hgrad hgpt
  rw [← hγeq] at hsw
  obtain ⟨_hγ, w, F, G, hwb0, hred, _hFm, _hGm, hFb, hGb⟩ := hsw
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hμγ : 0 < μ * γ := mul_pos hμ hγ
  obtain ⟨v, hvc, hvw, hvmem, hvlim, hvdec⟩ := hT (ε / μ) (μ * γ) hεμ hμγ F G w hred
    (lt_of_le_of_lt hFb ENNReal.ofReal_lt_top) (lt_of_le_of_lt hGb ENNReal.ofReal_lt_top)
  -- the vertical average `b`, its continuity and bound; `v = b` on `ball(R/2)`
  obtain ⟨b, hbdef⟩ : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  have hbc : ContinuousOn b (Metric.ball 0 R) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbdW
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbdW t ht
  have hvb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2), v t = b t := by
    have hae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))]
        b := by
      rw [hbdef]
      refine hvw.trans ?_
      filter_upwards [hwb0] with t ht
      exact ht.trans (sub_zero _)
    exact fun t ht => Measure.eqOn_open_of_ae_eq hae isOpen_ball hvc
      (hbc.mono (ball_subset_ball (by linarith))) ht
  have hv0 : v 0 = b 0 := hvb 0 (mem_ball_self hR2)
  have hb0 : |b 0| ≤ K := hbK 0 (mem_ball_self hR)
  have hvK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2), |v t| ≤ K := by
    intro t ht; rw [hvb t ht]; exact hbK t (ball_subset_ball (by linarith) ht)
  have hA₀ := section5_tg_outer_le hd hR2 (c := v 0) (by rw [hv0]; exact hb0) v hvc hvK hvmem
    hvlim
  refine ⟨b 0, hb0, ?_⟩
  -- sphere decay of `b` around `b(0)` (third Proposition 5.1 clause, `a₀ = min(α₀(μγ), 1)`)
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (CT * (2 * CA * (Kg * K) + 2 * K) * max 1 μ⁻¹ *
          (ε + ρ ^ 2) ^ ((β : ℝ) / 2)) := by
    intro ρ hρ hρR
    obtain ⟨-, -, h3⟩ := hvdec ρ hρ (by linarith)
    have h4 := h3 hpa hpδ
    rw [← hβeq] at h4
    have hcongr : eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) =
        eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) := by
      rw [hv0]
      refine eLpNorm_congr_ae ?_
      filter_upwards [section5_sphere_ae_mem_ball (n - 1) hd hρ (by linarith : ρ < R / 2)]
        with t ht
      rw [hvb t ht]
    rw [hcongr]
    exact h4.trans (section5_tg_decay_arith hCT.le hCA.le hKgK hK hε hμ hβ0 hβ1 hFb hGb hA₀)
  -- vertical deviation from `b`
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4),
      ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
        (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) - b t| ≤
        Kg * K * (1 + 6 * (1 + M 0 + M 1)) * max 1 R * (ε + ‖t‖ ^ 2) ^ ((β : ℝ) / 2) := by
    rw [hbdef]
    exact section5_ts_vertical_dev hR hc₁ hc₂ hε hεR16 hKgK hβ0 hβ1 a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x (by rw [hW]; exact hx)).differentiableAt
        (hWo.mem_nhds (by rw [hW]; exact hx))) hVcW hVbdW hgrad
  -- averaged bound
  have hA5x := hA5 β hβ1' ε (CT * (2 * CA * (Kg * K) + 2 * K) * max 1 μ⁻¹)
    (Kg * K * (1 + 6 * (1 + M 0 + M 1)) * max 1 R) (b 0) a Q (fun i => (h i).val) V b hε hεR16
    (by positivity) (by positivity) hgeom hVcW (hbc.mono (ball_subset_ball (by linarith)))
    hvert hdecay
  intro x₀ hx₀
  have hm := hA5x x₀ hx₀
  dsimp only at hm
  refine hm.trans (le_of_eq ?_)
  congr 1; ring

end PaperFormalization.Internal
