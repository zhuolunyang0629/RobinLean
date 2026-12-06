module

public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5UHThinSymmetricFibre
public import PaperFormalization.Internal.Section5UHThinSymmetricVertical
public import PaperFormalization.Internal.Section5UHThinSymmetricSphere
public import PaperFormalization.Internal.Section5UHPatchAmplitude
public import PaperFormalization.Internal.Section5UHReducedData
public import PaperFormalization.Internal.Section5UHPatchDecay
public import PaperFormalization.Internal.Section5GapScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): the core estimate for a fixed Proposition 5.1 exponent `σ'`

Given Proposition 5.1 and Theorem 3.1 as hypotheses: first estimate of Theorem 3.1 at the fixed exponent θ ⇒ `|∇V| ≤ C K ρ⁻¹`;
reduced data bounds ⇒ reduced problem; Proposition 5.1 (first clause, exponent `σ'`) ⇒ sphere decay of the reduced function `b`, whose
sphere means vanish by oddness; patch amplitude estimate + first estimate of Theorem 3.1 + pointwise patch amplitude ⇒ amplitude and gradient at the small
centres; the far centres use the bound `|V| ≤ K` and the gradient bound of Theorem 3.1. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-! ### the core estimate, for a fixed Proposition 5.1 exponent `σ'` and gap `δ` -/

theorem section5_ts_core (hT51 : section5_reduced_decay_statement)
    (hS3 : section3_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (γ₀ μ R c₁ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hγ₀ : 0 < γ₀) (hc₁ : 0 < c₁) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (σ' : ℝ≥0) (hσ'0 : 0 < σ') (hσ'σ : σ' ≤ σ) (hσ'θ : σ' ≤ θ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ (γ : ℝ), 0 < γ → γ₀ ≤ γ →
    1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) ≠
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2) 1 →
    δ ≤ |1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ) -
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2) 1| →
    ∀ β : ℝ≥0, (β : ℝ) = min (min ((-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2) 1)
        (1 + (σ' : ℝ) - 2 * (1 / 2 : ℝ)) →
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
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ j : Fin (n - 1),
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
    V (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -V x) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
    |V x| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
    ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by
  have hd : 1 ≤ n - 1 := by omega
  have hM0 := hM 0
  have hM1 := hM 1
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith
  obtain ⟨C₁, hC₁, hA1⟩ := section5_s3_global_representative hS3 n hn θ hθ hθ1 γ₀ R c₁
    (1 + M 0 + M 1) hγ₀ hR hc₁ hc₂
  obtain ⟨CA, hCA, hA3⟩ := section5_reduced_data_bounds n hn γ₀ μ R σ θ σ' M hμ hR hσ hσ1 hγ₀
    hσ'0 hσ'σ hσ'θ hM
  have hR2 : (0 : ℝ) < R / 2 := by positivity
  obtain ⟨CT, hCT, hT⟩ := hT51 n hn hd (R / 2) hR2 (σ' : ℝ) (1 / 2) δ 1
    (by exact_mod_cast hσ'0) (by norm_num) (by norm_num) hδ one_pos
  obtain ⟨C5, hC5, hA5⟩ := section5_patch_l2_from_sphere_decay n hd R c₁ (1 + M 0 + M 1) hR hc₁ hc₂
  obtain ⟨CB, hCB, hB11⟩ := section5_patch_amplitude n R c₁ (1 + M 0 + M 1) hR hc₁ hc₂
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = max 1 (4 * C₁ * (1 + 2 * max 1 R)) := ⟨_, rfl⟩
  have hKg1 : 1 ≤ Kg := by rw [hKg]; exact le_max_left _ _
  have hKgC : 4 * C₁ * (1 + 2 * max 1 R) ≤ Kg := by rw [hKg]; exact le_max_right _ _
  have hKg0 : 0 ≤ Kg := by linarith
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : ℝ, Q₀ = C5 * (CT * (2 * CA * Kg + 2) +
      Kg * (1 + 6 * (1 + M 0 + M 1)) * max 1 R) := ⟨_, rfl⟩
  have hQ₀0 : 0 ≤ Q₀ := by rw [hQ₀]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = C₁ * (Q₀ + 2 * max 1 R) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hm16 : (1 : ℝ) ≤ max 1 (R / 16)⁻¹ := le_max_left _ _
  refine ⟨max (max (CB * (Q₀ + Λ)) (4 * Λ)) (max (max 1 (R / 16)⁻¹) (Kg * max 1 (R / 16)⁻¹)),
    lt_of_lt_of_le zero_lt_one (hm16.trans ((le_max_left _ _).trans (le_max_right _ _))), ?_⟩
  intro C hC γ hγ hγγ hpa hpδ β hβeq ε hε hεR4 hεR16 h hgeom hnorm hquad a Q W hb hl hW g u V K hK
    hsol hV hVu hVbd hg0 hgθ j heven hodd
  have hβσ' : (β : ℝ) ≤ σ' := by
    rw [hβeq]; exact (min_le_right _ _).trans (le_of_eq (by ring))
  have hβθ : (β : ℝ) ≤ θ := hβσ'.trans (by exact_mod_cast hσ'θ)
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hβ1 : (β : ℝ) ≤ 1 := hβθ.trans hθ1'
  have hβ0 : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hβ1' : β ≤ 1 := by exact_mod_cast hβ1
  have hWo : IsOpen (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen
  have hgapW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R (fun i => (h i).val) ξ s =
        section3GapSet Set.univ a Q ε R (fun i => (h i).val) ξ s :=
    fun ξ s => section5_ts_gapSet_W hW ξ s
  have hsub2 : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx; rw [hW]; exact section5_ts_gapSet_mono (by linarith) hx
  have hNsubW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) ξ s ⊆
        (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ s; rw [← hgapW ξ s]; exact section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  have hhc : ∀ i, ContinuousOn ((fun i => (h i).val) i) (Metric.ball 0 R) :=
    fun i => (hgeom.1 i).2.2.continuousOn
  have hNopen : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      IsOpen (section3GapSet Set.univ a Q ε R (fun i => (h i).val) ξ s) :=
    fun ξ s => section5_uh_gap_set_isOpen a Q ε R (fun i => (h i).val) hhc ξ s
  have hVcW : ContinuousOn V (section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R) := by
    rw [← hW]; exact hV.continuousOn
  have hVbdW : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R, |V x| ≤ K := by
    intro x hx; rw [← hW] at hx; exact hVbd x hx
  -- the first estimate of Theorem 3.1 at every legal centre
  obtain ⟨C₂, -, hA1γ⟩ := hA1 γ hγγ
  have hA1x := hA1γ ε hε hεR4 a Q (fun i => (h i).val) hgeom W hb hl hW g u V
    (fun i => lt_of_le_of_lt (hgθ i) ENNReal.ofReal_lt_top) hsol hV hVu
  have hcentre : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      ∀ m : ℝ, 0 ≤ m →
      section3AverageL2 (section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) V ≤ ENNReal.ofReal m →
      ∀ y ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst),
      ‖fderiv ℝ V y‖ ≤ C₁ * (m + section3Scale ε (Q (x₀ - a)).fst ^ (θ : ℝ) * (2 * K)) /
        section3Scale ε (Q (x₀ - a)).fst := by
    intro x₀ hx₀ m hm havg y hy
    have hx₀W : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R
        (fun i => (h i).val) 0 (R / 2) := by
      rw [hgapW]; exact hx₀
    have hξ : ‖(Q (x₀ - a)).fst‖ ≤ R / 2 := by
      have := hx₀.2.2.2.2; rw [sub_zero] at this; exact this.le
    have hleg := (section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16 hξ).le
    obtain ⟨hL1, -⟩ := hA1x x₀ hx₀W hleg
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hsubN₂ : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R (fun i => (h i).val)
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
          (W : Set (EuclideanSpace ℝ (Fin n))) :=
      section5_sg_gapSet_subset _ _ _ _ _ _ _ _
    refine section5_ts_grad_of_s3 hr hC₁.le hm (by positivity) (by positivity) hL1 ?_
      (section5_ts_J_zero g hg0 _) (section5_ts_G_le hK g hgθ _ _) y (by rw [hgapW]; exact hy)
    rw [section5_ts_avgL2_congr (hgapW _ _) (g := V) ?_]
    · exact havg
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubN₂ hVu] with x hx
      rw [hg0 0, hg0 1, ← hx]; ring
  -- step 1: gradient bound `‖∇V‖ ≤ Kg K (ε + |t|²)^{-1/2}` on the half gap
  have hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hr : 0 < section3Scale ε (Q (x - a)).fst := by unfold section3Scale; positivity
    have hmeas := (hNopen (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)).measurableSet
    have havg : section3AverageL2 (section3GapSet Set.univ a Q ε R (fun i => (h i).val)
        (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)) V ≤ ENNReal.ofReal K :=
      section5_ts_avgL2_le _ V K ((hV.continuousOn.mono (hNsubW _ _)).aestronglyMeasurable hmeas)
        ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun y hy => hVbd y (hNsubW _ _ hy)))
    have hxN : x ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x - a)).fst
        (section3Scale ε (Q (x - a)).fst) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
    have h1 := hcentre x hx K hK havg x hxN
    have hξ : ‖(Q (x - a)).fst‖ ≤ R / 2 := by
      have := hx.2.2.2.2; rw [sub_zero] at this; exact this.le
    have hleg := section5_legal_small_gap_scale (n - 1) R ε (Q (x - a)).fst hR hε hεR16 hξ
    have hrR : section3Scale ε (Q (x - a)).fst ≤ R := by linarith [norm_nonneg (Q (x - a)).fst]
    have h2 := section5_ts_grad_arith (r := section3Scale ε (Q (x - a)).fst) hC₁.le hK
      (by positivity) hθ1' (by positivity : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2) rfl hrR h1
    calc ‖fderiv ℝ V x‖ ≤ 4 * C₁ * (1 + 2 * max 1 R) * K *
          (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by gcongr
  -- step 2: the reduced problem
  have hgpt : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ Kg * K * ‖t‖ ^ (θ : ℝ) := by
    intro i t ht
    have hs : section3HolderSeminorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K := by
      refine le_trans ?_ (hgθ i); unfold section3HolderNorm; exact le_add_self
    have h1 := section5_ts_holder_pt hK hs t ht 0 (mem_ball_self hR)
    rw [hg0 i, sub_zero, sub_zero] at h1
    calc |g i t| ≤ K * ‖t‖ ^ (θ : ℝ) := h1
      _ ≤ Kg * K * ‖t‖ ^ (θ : ℝ) := by gcongr; exact le_mul_of_one_le_left hK hKg1
  have hKgK : 0 ≤ Kg * K := mul_nonneg hKg0 hK
  obtain ⟨w, F, G, hwb, hred, hFb, hGb⟩ := hA3 γ hγ hγγ ε hε c₁ (1 + M 0 + M 1) hc₁ hc₂ h hgeom
    hnorm hquad a Q W hb hl hW g u V (Kg * K) hKgK hsol hV hVu
    (fun x hx => (hVbd x hx).trans (le_mul_of_one_le_left hK hKg1)) hgrad hgpt
  -- step 3: Proposition 5.1 for the reduced problem
  have hεμ : 0 < ε / μ := div_pos hε hμ
  have hμγ : 0 < μ * γ := mul_pos hμ hγ
  obtain ⟨v, hvc, hvw, hvmem, hvlim, hvdec⟩ := hT (ε / μ) (μ * γ) hεμ hμγ F G w hred
    (lt_of_le_of_lt hFb ENNReal.ofReal_lt_top) (lt_of_le_of_lt hGb ENNReal.ofReal_lt_top)
  -- step 4: the vertical average `b`, its continuity, bound and oddness
  obtain ⟨b, hbdef⟩ : ∃ b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, b = fun t =>
      (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) :=
    ⟨_, rfl⟩
  have hbc : ContinuousOn b (Metric.ball 0 R) := by
    rw [hbdef]; exact section5_ts_b_continuousOn hε hc₁ a Q hgeom V hVcW hVbdW
  have hbK : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |b t| ≤ K := by
    intro t ht; rw [hbdef]; exact section5_ts_b_le hε hc₁ a Q hgeom V hVbdW t ht
  have hbodd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      b (section5ReflE j t) = -b t := by
    intro t ht; rw [hbdef]
    exact section5_ts_b_odd hε hc₁ a Q hgeom V j heven
      (fun x hx => hodd x (by rw [hW]; exact hx)) t ht
  have hvb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2), v t = b t := by
    have hae : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2))] b := by
      rw [hbdef]; exact hvw.trans hwb
    exact fun t ht => Measure.eqOn_open_of_ae_eq hae isOpen_ball hvc
      (hbc.mono (ball_subset_ball (by linarith))) ht
  -- step 5: sphere decay of `b` (oddness kills the sphere means)
  have hsd := section5_ts_sphere_decay hd hR2 hK v b hvc hvb
    (fun t ht => hbK t (ball_subset_ball (by linarith) ht)) j
    (fun t ht => hbodd t (ball_subset_ball (by linarith) ht)) hvmem hvlim _ (e := (β : ℝ))
    (fun R' hR' hR'lt => by
      obtain ⟨h1, -, -⟩ := hvdec R' hR' hR'lt
      have h2 := h1 hpa hpδ
      rw [← hβeq] at h2
      exact h2)
  have hdecay : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal (CT * (2 * CA * (Kg * K) + 2 * K) * (ε + ρ ^ 2) ^ ((β : ℝ) / 2)) := by
    intro ρ hρ hρR
    exact (hsd ρ hρ (by linarith)).trans (section5_ts_decay_arith hCT.le hCA.le hKgK hK hρ
      (by linarith [sq_nonneg ρ] : ρ ^ 2 ≤ ε + ρ ^ 2) hβ0 hFb hGb)
  -- step 6: vertical deviation from `b`
  have hvert : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4), ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t +
        (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε)))) - b t| ≤
        Kg * K * (1 + 6 * (1 + M 0 + M 1)) * max 1 R * (ε + ‖t‖ ^ 2) ^ ((β : ℝ) / 2) := by
    rw [hbdef]
    exact section5_ts_vertical_dev hR hc₁ hc₂ hε hεR16 hKgK hβ0 hβ1 a Q hgeom V
      (fun x hx => (hV.differentiableOn one_ne_zero x (by rw [hW]; exact hx)).differentiableAt
        (hWo.mem_nhds (by rw [hW]; exact hx))) hVcW hVbdW hgrad
  -- step 7: patch amplitude and gradient at the small centres (patch amplitude estimate, first estimate of Theorem 3.1, pointwise patch amplitude)
  have hA5x := hA5 β hβ1' ε (CT * (2 * CA * (Kg * K) + 2 * K))
    (Kg * K * (1 + 6 * (1 + M 0 + M 1)) * max 1 R) 0 a Q (fun i => (h i).val) V b hε hεR16
    (by positivity) (by positivity) hgeom hVcW (hbc.mono (ball_subset_ball (by linarith)))
    hvert hdecay
  have hsmall : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 16),
      |V x₀| ≤ CB * (Q₀ + Λ) * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) ∧
      ‖fderiv ℝ V x₀‖ ≤ 4 * Λ * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by
    intro x₀ hx₀
    have hx₀2 := section5_ts_gapSet_mono (by linarith : R / 16 ≤ R / 2) hx₀
    have hm := hA5x x₀ hx₀
    dsimp only at hm
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hV0 : (fun x => V x - 0) = V := by funext x; ring
    have hmQ : C5 * (CT * (2 * CA * (Kg * K) + 2 * K) +
        Kg * K * (1 + 6 * (1 + M 0 + M 1)) * max 1 R) *
          section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ) =
        Q₀ * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ) := by
      rw [hQ₀]; ring
    rw [hV0, hmQ] at hm
    have hgN := hcentre x₀ hx₀2 _ (by positivity) hm
    have hξ : ‖(Q (x₀ - a)).fst‖ ≤ R / 2 := by
      have := hx₀2.2.2.2.2; rw [sub_zero] at this; exact this.le
    have hleg := section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16 hξ
    have hrR : section3Scale ε (Q (x₀ - a)).fst ≤ R := by
      linarith [norm_nonneg (Q (x₀ - a)).fst]
    obtain ⟨har1, har2⟩ := section5_ts_near_arith (CB := CB) hC₁.le hQ₀0 hK hr hrR hβθ hθ1' hβ0
    rw [← hΛ] at har1 har2
    have hLN : ∀ y ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst),
        ‖fderiv ℝ V y‖ ≤ Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1) :=
      fun y hy => (hgN y hy).trans har1
    have hdiffN : DifferentiableOn ℝ V (section3GapSet Set.univ a Q ε R (fun i => (h i).val)
        (Q (x₀ - a)).fst (section3Scale ε (Q (x₀ - a)).fst)) :=
      (hV.differentiableOn one_ne_zero).mono (hNsubW _ _)
    have hamp := hB11 ε 0 (Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1))
      (Q₀ * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ)) a Q (fun i => (h i).val) V x₀ hε hεR16
      (by positivity) (by positivity) hgeom hx₀2 hdiffN hLN (by rw [hV0]; exact hm)
    rw [har2, sub_zero] at hamp
    have hxN : x₀ ∈ section3GapSet Set.univ a Q ε R (fun i => (h i).val) (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst) :=
      ⟨trivial, hx₀2.2.1, hx₀2.2.2.1, hx₀2.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
    obtain ⟨hs1, hs2⟩ := section5_ts_scale_rpow hε (Q (x₀ - a)).fst hβ0 hβ1
    constructor
    · calc |V x₀| ≤ CB * (Q₀ + Λ) * K * section3Scale ε (Q (x₀ - a)).fst ^ (β : ℝ) := hamp
        _ ≤ CB * (Q₀ + Λ) * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ ((β : ℝ) / 2) := by gcongr
    · calc ‖fderiv ℝ V x₀‖ ≤ Λ * K * section3Scale ε (Q (x₀ - a)).fst ^ ((β : ℝ) - 1) :=
            hLN x₀ hxN
        _ ≤ Λ * K * (4 * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2)) := by gcongr
        _ = 4 * Λ * K * (ε + ‖(Q (x₀ - a)).fst‖ ^ 2) ^ (((β : ℝ) - 1) / 2) := by ring
  -- step 8: assembly (near centres by step 7, far centres by step 1)
  exact section5_ts_assemble hR hε hK hKg0 hβ0 hβ1 a Q _ V (fun x hx => hVbd x (hsub2 x hx)) hgrad hsmall
    hC

end PaperFormalization.Internal
