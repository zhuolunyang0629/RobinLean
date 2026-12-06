module

public import PaperFormalization.Internal.Section5RadialTraceCauchy
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.Section5SphereScaling
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # Radial L2 trace of a continuous H1 function on the ball (Section 5). -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Metric PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ENNReal NNReal ContDiff Topology

namespace PaperFormalization.Internal

theorem section5_radial_trace_limit (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgm : Measurable g)
    (hv : ContinuousOn v (ball 0 R))
    (hvg : has_weak_gradient_on ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ v g)
    (hM : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 ≠ ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp f 2 (section5SphereProbability d hd 1 zero_lt_one) ∧
      Tendsto (fun r : ℝ => eLpNorm (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - f θ) 2
        (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R) (𝓝 0) := by
  obtain ⟨c0, hc0, hdist⟩ := section5_radial_slice_dist d hd hR v g hgm hv hvg hM
  have hR2 : 0 < R / 2 := half_pos hR
  set σ := section5SphereProbability d hd 1 zero_lt_one with hσ
  have : IsProbabilityMeasure σ := ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  let Φ : ℝ → Lp ℝ 2 σ := fun r =>
    if h : 0 < r ∧ r < R then (section5_radial_memLp_slice d hd h.1 h.2 v hv).toLp _ else 0
  have hΦ : ∀ r, 0 < r → r < R → (Φ r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ]
      fun x => v (r • x) := fun r h0 h1 => by
    simp only [Φ, h0, h1, and_self, ↓reduceDIte]
    exact MemLp.coeFn_toLp _
  have hΦd : ∀ r s, R / 2 ≤ r → r ≤ s → s < R → dist (Φ s) (Φ r) ^ 2 ≤ c0 * (s - r) := by
    intro r s hr hrs hsR
    have hr0 : 0 < r := hR2.trans_le hr
    have : dist (Φ s) (Φ r) = (eLpNorm (fun x => v (s • x) - v (r • x)) 2 σ).toReal := by
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (Φ s) (Φ r), hΦ s (hr0.trans_le hrs) hsR,
        hΦ r hr0 (lt_of_le_of_lt hrs hsR)] with x hx1 hx2 hx3
      rw [hx1]
      simp [hx2, hx3]
    rw [this]
    exact hdist r s hr hrs hsR
  have hcauchy : Cauchy (Filter.map Φ (𝓝[<] R)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := ε ^ 2 / (c0 + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hlt : max (R / 2) (R - δ) < R := max_lt (by linarith) (by linarith)
    have key : ∀ a b : ℝ, a ∈ Ioo (max (R / 2) (R - δ)) R → b ∈ Ioo (max (R / 2) (R - δ)) R →
        a ≤ b → dist (Φ b) (Φ a) < ε := by
      intro a b ha hb hab
      have h1 := hΦd a b (le_trans (le_max_left _ _) ha.1.le) hab hb.2
      have h2 : b - a < δ := by
        have := lt_of_le_of_lt (le_max_right _ _) ha.1
        linarith [hb.2]
      have h3 : c0 * (b - a) ≤ c0 * δ := by gcongr
      have h4 : c0 * δ < ε ^ 2 := by
        rw [hδdef, mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sq_nonneg ε, sq_pos_of_pos hε]
      by_contra hcon
      replace hcon := not_lt.mp hcon
      nlinarith [dist_nonneg (x := Φ b) (y := Φ a)]
    refine ⟨Φ '' Ioo (max (R / 2) (R - δ)) R, Filter.image_mem_map (Ioo_mem_nhdsLT hlt), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hab
    · rw [dist_comm]; exact key a b ha hb hab
    · exact key b a hb ha hab
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨L, Lp.memLp L, ?_⟩
  have h1 : Tendsto (fun r => ‖Φ r - L‖ₑ) (𝓝[<] R) (𝓝 0) := by
    simpa using (hL.sub_const L).enorm
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show R / 2 < R by linarith)] with r hr
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (Φ r) L, hΦ r (hR2.trans hr.1) hr.2] with x hx1 hx2
  rw [hx1]
  simp [hx2]

theorem section5_continuous_h1_radial_trace : ∀ (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (u : ↥(PaperFormalization.Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin d) → ℝ),
    ContinuousOn v (Metric.ball 0 R) →
    v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst →
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, Set.EqOn w v (Metric.ball 0 R) ∧
      MemLp w 2 (section5SphereProbability d hd R hR) ∧
      Tendsto (fun r : ℝ => eLpNorm (fun θ : EuclideanSpace ℝ (Fin d) => w (r • θ) - w (R • θ)) 2
        (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R) (𝓝 0) := by
  intro d hd R hR B u v hv hae
  classical
  have hwg : has_weak_gradient_on B (u.val.fst : EuclideanSpace ℝ (Fin d) → ℝ)
      (u.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := u.property
  have hvg : has_weak_gradient_on B v
      (u.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (has_weak_gradient_on_congr_ae hae Filter.EventuallyEq.rfl).mpr hwg
  have hgm : Measurable (u.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (Lp.stronglyMeasurable _).measurable
  have hM : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖(u.val.snd : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) x‖ₑ ^ 2 ≠ ⊤ := by
    have h : eLpNorm (u.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)) ^ 2 =
        ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖(u.val.snd : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) x‖ₑ ^ 2 := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        (Lp.stronglyMeasurable (u.val.snd)).aestronglyMeasurable
    rw [← h]
    exact (ENNReal.pow_lt_top (Lp.memLp u.val.snd).eLpNorm_lt_top).ne
  obtain ⟨f, hf, hlim⟩ := section5_radial_trace_limit d hd hR v _ hgm hv hvg hM
  have hR2 : 0 < R / 2 := half_pos hR
  have hnR : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ‖R • θ‖ = R := fun θ hθ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hθ, mul_one]
  have hwR : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
      (fun x => if ‖x‖ < R then v x else f (R⁻¹ • x)) (R • θ) = f θ := fun θ hθ => by
    show (if ‖R • θ‖ < R then v (R • θ) else f (R⁻¹ • R • θ)) = f θ
    have hn : ¬ (‖R • θ‖ < R) := by rw [hnR θ hθ]; exact lt_irrefl R
    simp only [hn, ↓reduceIte, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  refine ⟨fun x => if ‖x‖ < R then v x else f (R⁻¹ • x),
    fun x hx => by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
      simp only [hx', ↓reduceIte], ?_, ?_⟩
  · have hmap := section5_sphere_scaling d hd R hR
    have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => R • t) :=
      measurableEmbedding_const_smul₀ hR.ne'
    rw [← hmap, he.memLp_map_measure_iff]
    refine (memLp_congr_ae ?_).mpr hf
    filter_upwards [section5_radial_sphere_ae_norm d hd 1 zero_lt_one] with θ hθ
    exact hwR θ hθ
  · refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show R / 2 < R by linarith)] with r hr
    apply eLpNorm_congr_ae
    filter_upwards [section5_radial_sphere_ae_norm d hd 1 zero_lt_one] with θ hθ
    have hnr : ‖r • θ‖ < R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hR2.trans hr.1), hθ, mul_one]
      exact hr.2
    have e1 : (fun x => if ‖x‖ < R then v x else f (R⁻¹ • x)) (r • θ) = v (r • θ) :=
      by simp only [hnr, ↓reduceIte]
    show v (r • θ) - f θ = (fun x => if ‖x‖ < R then v x else f (R⁻¹ • x)) (r • θ) -
      (fun x => if ‖x‖ < R then v x else f (R⁻¹ • x)) (R • θ)
    rw [e1, hwR θ hθ]

end PaperFormalization.Internal
