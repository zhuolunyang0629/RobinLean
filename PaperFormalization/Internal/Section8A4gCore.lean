module

public import PaperFormalization.Internal.Section8A4gStart
public import PaperFormalization.Internal.Section8A4gDecay
public import PaperFormalization.Internal.Section5UHStatementsA2
public import PaperFormalization.Internal.Section5UHPatchAmplitude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 8, the core estimate for fixed `γ̄` and σ'

Variable analogue of `section5_tg_core`, with the producers: the variable Theorem 3.1 (through `section8_a4g_grad_start`),
the vertical bound, the crude weighted estimate (through `section8_a4g_patch_decay`) as hypotheses. Second variable Theorem 3.1 estimate + the vertical bound (vertical derivative on
`Ω_{3R/8}`) + the Lemma 5.5 bound at the centres `|ξ| < R/16`; first variable Theorem 3.1 estimate and `|V − c₀| ≤ 2K` at the other centres
(`section5_ts_assemble`). The constants do not depend on `Γ`, `ε`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

theorem section8_a4g_core (hT51 : section5_reduced_decay_statement)
    (hD : section3_dong27_laminate_statement)
    (hT31 : s8_local_estimates_statement)
    (hGT : Internal.section5_a01_gt811_smooth_statement)
    (hA2 : s8_vertical_bound_statement)
    (hSW : s8_crude_weighted_statement)
    (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ)
    (σ' : ℝ≥0) (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hσ'θ : σ' ≤ θ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hpa : 1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) ≠
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1)
    (hpδ : δ₀ ≤ |1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) -
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1|)
    (β : ℝ≥0) (hβeq : (β : ℝ) = min (min ((-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2) 1) (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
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
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∃ c₀ : ℝ, |c₀| ≤ K ∧
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x - c₀| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  obtain ⟨Kg, hKg1, C₂, hC₂, hst⟩ := section8_a4g_grad_start hD hT31 n hn γ₀ Λ R c₁ (1 + M 0 + M 1)
    θ hR hγ₀ hc₁ hc₂ hθ hθ1
  obtain ⟨Q₀, hQ₀0, hdec⟩ := section8_a4g_patch_decay hT51 hSW n hn γ₀ Λ μ R c₁ σ θ M hμ hR hσ hσ1
    hγ₀ hc₁ hθ1 hM γ hγ σ' hσ'0 hσ'σ hσ'θ δ₀ hδ₀ hpa hpδ β hβeq Kg hKg1
  obtain ⟨CA2, hCA2, hA2x⟩ := hA2 hD hGT n hn θ hθ hθ1 γ₀ Λ R c₁ (1 + M 0 + M 1) hγ₀ hR hc₁ hc₂
  obtain ⟨CB, hCB, hB11⟩ := section5_patch_amplitude n R c₁ (1 + M 0 + M 1) hR hc₁ hc₂
  have hKg0 : 0 ≤ Kg := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = C₂ * (2 * Q₀ + 2 * max 1 R + CA2 * max 1 R) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = max (max (CB * (Q₀ + Λ)) (4 * Λ))
      (max (max 1 (R / 16)⁻¹) (Kg * max 1 (R / 16)⁻¹)) := ⟨_, rfl⟩
  have hC₃1 : 1 ≤ C₃ := by
    rw [hC₃]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨2 * C₃, by linarith, ?_⟩
  intro ε hε hεR4 hεR16 h hgeom hnorm hquad a Q W hb hl hW Γ g u V K hK hbond hγeq hsol hV hVu hVbd hg0 hgθ
  have hβσ' : (β : ℝ) ≤ σ' := by
    rw [hβeq]; exact (min_le_right _ _).trans (le_of_eq (by ring))
  have hβθ : (β : ℝ) ≤ θ := hβσ'.trans (by exact_mod_cast hσ'θ)
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hβ1 : (β : ℝ) ≤ 1 := hβθ.trans hθ1'
  have hβ0 : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hgapW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R (fun i => (h i).val) ξ s =
        section3GapSet Set.univ a Q ε R (fun i => (h i).val) ξ s :=
    fun ξ s => section5_ts_gapSet_W hW ξ s
  have hNsubW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) ξ s ⊆
        (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ s; rw [← hgapW ξ s]; exact section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  have hsub2 : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx; rw [hW]; exact section5_ts_gapSet_mono (by linarith) hx
  -- step 1: both Theorem 3.1 estimates
  obtain ⟨hgrad, hcentre2⟩ := hst ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW Γ g u V K
    hK hbond hsol hV hVu hVbd hg0 hgθ
  -- the datum bound `|g i t| ≤ Kg K |t|^θ`
  have hgpt : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ Kg * K * ‖t‖ ^ (θ : ℝ) := by
    intro i t ht
    have hs : section3HolderSeminorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K := by
      refine le_trans ?_ (hgθ i); unfold section3HolderNorm; exact le_add_self
    have h1 := section5_ts_holder_pt hK hs t ht 0 (mem_ball_self hR)
    rw [hg0 i, sub_zero, sub_zero] at h1
    calc |g i t| ≤ K * ‖t‖ ^ (θ : ℝ) := h1
      _ ≤ Kg * K * ‖t‖ ^ (θ : ℝ) := by gcongr; exact le_mul_of_one_le_left hK hKg1
  -- steps 2–6: patch L² bound around the centre value `c₀`
  obtain ⟨c₀, hc₀, hpatch⟩ := hdec ε hε hεR4 hεR16 h hgeom hnorm hquad a Q W hb hl hW Γ g u V K hK
    hbond hγeq hsol hV hVu hVbd hgpt hgrad
  -- the vertical derivative on `Ω_{3R/8}`
  have hvd := hA2x ε hε hεR4 hεR16 a Q (fun i => (h i).val) hgeom W hb hl hW Γ g u V K hK hbond hsol
    hV hVu hVbd hg0 hgθ
  refine ⟨c₀, hc₀, ?_⟩
  -- step 7: the small centres (second Theorem 3.1 estimate, the vertical bound, the Lemma 5.5 bound)
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 16),
      |V x₀ - c₀| ≤ CB * (Q₀ + Λ) * (2 * K) * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
      ‖fderiv ℝ (fun x => V x - c₀) x₀‖ ≤
        4 * Λ * (2 * K) * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by
    intro x₀ hx₀
    have hx₀2 := section5_ts_gapSet_mono (by linarith : R / 16 ≤ R / 2) hx₀
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hξ : ‖(Q (x₀ - a)).fst‖ ≤ R / 2 := by
      have := hx₀2.2.2.2.2; rw [sub_zero] at this; exact this.le
    have hleg := section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16 hξ
    have hrR : section3Scale ε (Q (x₀ - a)).fst ≤ R := by
      linarith [norm_nonneg (Q (x₀ - a)).fst]
    have hm := hpatch x₀ hx₀
    have hsN : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst),
        |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤
          CA2 * K :=
      fun x hx => hvd x (section5_tg_patch_sub hR hε hεR16 hx₀ hx)
    have hgN := hcentre2 x₀ hx₀2 c₀ _ _ (by positivity) (by positivity) hm hsN
    have hLN : ∀ y ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst),
        ‖fderiv ℝ V y‖ ≤ Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1) := by
      intro y hy
      refine (hgN y hy).trans ?_
      rw [hΛ]
      exact section5_tg_near_arith hC₂.le hCA2.le hQ₀0 hK hr hrR hβθ hθ1' hβ0
    have hdiffN : DifferentiableOn ℝ V (section3GapSet Set.univ a Q ε R (fun i => (h i).val)
        (Q (x₀ - a)).fst (section3Scale ε (Q (x₀ - a)).fst)) :=
      (hV.differentiableOn one_ne_zero).mono (hNsubW _ _)
    have hamp := hB11 ε c₀ (Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1))
      (Q₀ * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ)) a Q (fun i => (h i).val) V x₀ hε
      hεR16 (by positivity) (by positivity) hgeom hx₀2 hdiffN hLN hm
    rw [section5_tg_amp_arith hr] at hamp
    have hxN : x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst) :=
      ⟨trivial, hx₀2.2.1, hx₀2.2.2.1, hx₀2.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
    obtain ⟨hs1, hs2⟩ := section5_ts_scale_rpow hε (Q (x₀ - a)).fst hβ0 hβ1
    have hρ0 : 0 ≤ (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := by positivity
    have hρ1 : 0 ≤ (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by positivity
    rw [fderiv_sub_const]
    constructor
    · calc |V x₀ - c₀| ≤ CB * (Q₀ + Λ) * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ) := hamp
        _ ≤ CB * (Q₀ + Λ) * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := by gcongr
        _ ≤ CB * (Q₀ + Λ) * (2 * K) * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := by
            gcongr; linarith
    · calc ‖fderiv ℝ V x₀‖ ≤ Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1) :=
            hLN x₀ hxN
        _ ≤ Λ * K * (4 * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)) := by gcongr
        _ = 4 * Λ * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by ring
        _ ≤ 4 * Λ * (2 * K) * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by
            gcongr; linarith
  -- step 8: assembly for `V - c₀` (near centres by step 7, far centres by step 1)
  have hbd : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      |V x - c₀| ≤ 2 * K := by
    intro x hx
    have h1 := hVbd x (hsub2 x hx)
    calc |V x - c₀| ≤ |V x| + |c₀| := abs_sub _ _
      _ ≤ 2 * K := by linarith
  have hgrad' : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      ‖fderiv ℝ (fun x => V x - c₀) x‖ ≤
        Kg * (2 * K) * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [fderiv_sub_const]
    refine (hgrad x hx).trans ?_
    gcongr; linarith
  have hasm := section5_ts_assemble hR hε (by positivity : (0 : ℝ) ≤ 2 * K) hKg0 hβ0 hβ1 a Q _
    (fun x => V x - c₀) hbd hgrad' hsmall (le_of_eq hC₃.symm)
  intro x hx
  obtain ⟨h1, h2⟩ := hasm x hx
  rw [fderiv_sub_const] at h2
  constructor
  · calc |V x - c₀| ≤ C₃ * (2 * K) * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := h1
      _ = 2 * C₃ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := by ring
  · calc ‖fderiv ℝ V x‖ ≤ C₃ * (2 * K) * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := h2
      _ = 2 * C₃ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by ring

end PaperFormalization.Internal
