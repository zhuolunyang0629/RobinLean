module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5L56FaceExtension
public import PaperFormalization.Internal.Section5L56FaceChart
public import PaperFormalization.Internal.Section5L56FaceLimit
public import PaperFormalization.Internal.GT836ConormalChartBasic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! # Lemma 5.6: `C¹,β` regularity of the face datum

`section5_l56_face_datum_c1_of` (from the extension of the derivative field) and `section5_l56_face_datum_c1`. The constant is
`Λ = (1 + Mh) + ((1 + Mh) (1 + Mh) + Mh (2R)^(1-β))`. -/

set_option autoImplicit false

public section

open Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4

/-- Regularity of the face datum, from the extension of the derivative field. -/
theorem section5_l56_face_datum_c1_of : section5_l56_face_datum_c1_of_statement := by
  intro hL3 n R β Mh hR hβ hβ1 hMh
  refine ⟨(1 + Mh) + ((1 + Mh) * (1 + Mh) + Mh * (2 * R) ^ ((1 : ℝ) - β)), by positivity, ?_⟩
  intro D a Q c hf hD h1 h2 p hcol v vM L K₀ hL hv hvM hvMc hbd hK
  have hch := section5_l56_face_chart_bounds hMh a Q c hf h1 h2
  obtain ⟨Dp, hpd, hDpn, hDpl, hpl⟩ := hch
  have hext := hL3 n β D (fderiv ℝ v) L hβ hL hbd
  obtain ⟨Ψ, hΨ, hΨn, hΨH⟩ := hext
  have hloc : ∀ t₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      p t₀ ∈ closure D ∧ (∀ K : ℝ, (∀ x ∈ D, |vM x| ≤ K) → |vM (p t₀)| ≤ K) ∧
        HasFDerivAt (fun t => vM (p t)) ((Ψ (p t₀)).comp (Dp t₀)) t₀ := by
    intro t₀ ht₀
    have hc := hcol t₀ ht₀
    obtain ⟨ν, hν, ρ, hρ, hsub, hmem⟩ := hc
    exact section5_l56_face_limit (p := p) hD hv hvM hvMc hΨ hL hβ hΨH hν hρ
      (fun t ht => hpd t (hsub ht)) (fun t ht => hDpn t (hsub ht)) hmem
  -- the derivative `g'` and its bounds on the ball
  have hfd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      fderiv ℝ (fun t => vM (p t)) t = (Ψ (p t)).comp (Dp t) :=
    fun t ht => (hloc t ht).2.2.fderiv
  have hg'n : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖(Ψ (p t)).comp (Dp t)‖ ≤ L * (1 + Mh) := fun t ht =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hΨn _ (hloc t ht).1) (hDpn t ht) (norm_nonneg _) hL)
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have hg'H : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖(Ψ (p t)).comp (Dp t) - (Ψ (p t')).comp (Dp t')‖ ≤
        L * ((1 + Mh) * (1 + Mh) + Mh * (2 * R) ^ ((1 : ℝ) - β)) * ‖t - t'‖ ^ (β : ℝ) := by
    intro t ht t' ht'
    have hd : ‖t - t'‖ ≤ 2 * R := by
      rw [mem_ball_zero_iff] at ht ht'
      calc ‖t - t'‖ ≤ ‖t‖ + ‖t'‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have haux := section5_l56_rpow_aux (norm_nonneg (t - t')) hd (by linarith : (1 : ℝ) ≤ 1 + Mh)
      hβ1'
    have hpp : ‖p t - p t'‖ ^ (β : ℝ) ≤ (1 + Mh) * ‖t - t'‖ ^ (β : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg _) (hpl t ht t' ht') hβ0).trans haux.1
    have e : (Ψ (p t)).comp (Dp t) - (Ψ (p t')).comp (Dp t') =
        (Ψ (p t) - Ψ (p t')).comp (Dp t) + (Ψ (p t')).comp (Dp t - Dp t') := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    have k1 : ‖(Ψ (p t) - Ψ (p t')).comp (Dp t)‖ ≤ L * ((1 + Mh) * ‖t - t'‖ ^ (β : ℝ)) * (1 + Mh) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((hΨH _ (hloc t ht).1 _ (hloc t' ht').1).trans
          (mul_le_mul_of_nonneg_left hpp hL)) (hDpn t ht) (norm_nonneg _) (by positivity))
    have k2 : ‖(Ψ (p t')).comp (Dp t - Dp t')‖ ≤
        L * (Mh * ((2 * R) ^ ((1 : ℝ) - β) * ‖t - t'‖ ^ (β : ℝ))) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hΨn _ (hloc t' ht').1) ((hDpl t ht t' ht').trans
          (mul_le_mul_of_nonneg_left haux.2 hMh)) (norm_nonneg _) hL)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    ring
  have hK' : 0 ≤ L * ((1 + Mh) * (1 + Mh) + Mh * (2 * R) ^ ((1 : ℝ) - β)) := by positivity
  have hcont : ContinuousOn (fun t => (Ψ (p t)).comp (Dp t))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hw : HolderWith (L * ((1 + Mh) * (1 + Mh) + Mh * (2 * R) ^ ((1 : ℝ) - β))).toNNReal β
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R => (Ψ (p x)).comp (Dp x)) :=
      gt836_chart_holderWith_of_dist_le fun x y => by
        rw [Real.coe_toNNReal _ hK', Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        exact hg'H x x.2 y y.2
    exact hw.continuous hβ
  refine ⟨?_, fun t ht => (hloc t ht).2.1 K₀ hK, ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun t ht => (hloc t ht).2.2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcont.congr hfd
  · have hsup : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
        (fderiv ℝ (fun t => vM (p t))) ≤ ENNReal.ofReal (L * (1 + Mh)) := by
      unfold section3SupNorm
      exact iSup_le fun x => ENNReal.ofReal_le_ofReal (by rw [hfd x x.2]; exact hg'n x x.2)
    have hsemi : section3HolderSeminorm β (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
        (fderiv ℝ (fun t => vM (p t))) ≤
          ENNReal.ofReal (L * ((1 + Mh) * (1 + Mh) + Mh * (2 * R) ^ ((1 : ℝ) - β))) :=
      gt836_chart_eHolderNorm_le hK' fun x hx y hy => by
        rw [hfd x hx, hfd y hy, dist_eq_norm, dist_eq_norm]
        exact hg'H x hx y hy
    refine (add_le_add hsup hsemi).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) hK']
    congr 1
    ring

/-- Regularity of the face datum. -/
theorem section5_l56_face_datum_c1 : section5_l56_face_datum_c1_statement :=
  section5_l56_face_datum_c1_of section5_l56_derivative_extension

end PaperFormalization.Internal

end
