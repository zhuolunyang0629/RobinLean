module

public import PaperFormalization.Internal.GT836DirichletChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Outer Dirichlet estimate, anisotropic chart: `C¹` regularity, Lipschitz and derivative bounds of the chart and its inverse -/

set_option autoImplicit false

public section

open scoped NNReal Topology

namespace PaperFormalization.Internal.GT836V11

theorem norm_toLp_le' {m : ℕ} (y : E m) (t : ℝ) :
    ‖(WithLp.toLp 2 (y, t) : WithLp 2 (E m × ℝ))‖ ≤ ‖y‖ + |t| := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg y, abs_nonneg t]

/-- The chart is `C¹` on `B(0, R)` whenever `s R ≤ r` and `b` is `C¹` on `B(0, r)`. -/
theorem chart_contDiffOn {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r R : ℝ} (hs : 0 < s)
    (hRs : s * R ≤ r) (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r)) :
    ContDiffOn ℝ 1 (chart a Q K b s M) (Metric.ball (0 : E n) R) := by
  have hfst : ContDiff ℝ 1 (fun z : E n => (K.symm z).fst) :=
    ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
      K.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ 1 (fun z : E n => (K.symm z).snd) :=
    ((WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp
      K.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hY : ContDiff ℝ 1 (fun z : E n => s • (K.symm z).fst) := hfst.const_smul s
  have hmaps : Set.MapsTo (fun z : E n => s • (K.symm z).fst) (Metric.ball 0 R)
      (Metric.ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖(K.symm z).fst‖ ≤ s * ‖z‖ :=
          mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le (x := K.symm z)).trans (K.symm.norm_map z).le) hs.le
      _ < s * R := mul_lt_mul_of_pos_left hz hs
      _ ≤ r := hRs
  have hb' : ContDiffOn ℝ 1 (fun z : E n => b (s • (K.symm z).fst)) (Metric.ball 0 R) :=
    hbC.comp hY.contDiffOn hmaps
  have hsnd' : ContDiff ℝ 1 (fun z : E n => s * (M + 1) * (K.symm z).snd) :=
    hsnd.const_smul (s * (M + 1))
  have hpair : ContDiffOn ℝ 1 (fun z : E n => (s • (K.symm z).fst,
      b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd)) (Metric.ball 0 R) :=
    hY.contDiffOn.prodMk (hb'.add hsnd'.contDiffOn)
  have hlin : ContDiff ℝ 1 (fun p : E (n - 1) × ℝ => Q.symm (WithLp.toLp 2 p)) :=
    (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).symm.toContinuousLinearMap).contDiff
  exact contDiffOn_const.add (hlin.comp_contDiffOn hpair)

/-- The inverse chart is Lipschitz (constant `3 / s`) on the part of space whose frame base
coordinate lies in `B(0, r)`. -/
theorem chartInv_lipschitz {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (hs : 0 < s)
    (hM : 0 < M) (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r)) :
    LipschitzOnWith (Real.toNNReal (3 / s)) (chartInv a Q K b s M)
      {x : E n | (Q (x - a)).fst ∈ Metric.ball 0 r} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx x' hx'
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [chartInv]
  have hQ : ‖Q (x - a) - Q (x' - a)‖ = dist x x' := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, dist_eq_norm]; congr 1; abel
  have hy : ‖(Q (x - a)).fst - (Q (x' - a)).fst‖ ≤ dist x x' :=
    hQ ▸ WithLp.norm_fst_le (x := Q (x - a) - Q (x' - a))
  have ht : |(Q (x - a)).snd - (Q (x' - a)).snd| ≤ dist x x' := by
    have := WithLp.norm_snd_le (x := Q (x - a) - Q (x' - a))
    rw [Real.norm_eq_abs, hQ] at this; exact this
  set y := (Q (x - a)).fst
  set t := (Q (x - a)).snd
  set y' := (Q (x' - a)).fst
  set t' := (Q (x' - a)).snd
  have hb : |b y - b y'| ≤ M * ‖y - y'‖ := by
    have := hbL.dist_le_mul y hx y' hx'
    rwa [Real.coe_toNNReal _ hM.le, Real.dist_eq, dist_eq_norm] at this
  have hsM : 0 < s * (M + 1) := by positivity
  have hd := dist_nonneg (x := x) (y := x')
  rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  have hu : ‖s⁻¹ • y - s⁻¹ • y'‖ ≤ dist x x' / s := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hy hs.le
  have hv : |(t - b y) / (s * (M + 1)) - (t' - b y') / (s * (M + 1))| ≤ 2 * dist x x' / s := by
    have e : (t - b y) / (s * (M + 1)) - (t' - b y') / (s * (M + 1)) =
        ((t - t') - (b y - b y')) / (s * (M + 1)) := by
      rw [div_sub_div_same]; ring_nf
    rw [e, abs_div, abs_of_pos hsM, div_le_iff₀ hsM]
    have e2 : 2 * dist x x' / s * (s * (M + 1)) = 2 * (M + 1) * dist x x' := by
      field_simp
    rw [e2]
    calc |(t - t') - (b y - b y')| ≤ |t - t'| + |b y - b y'| := abs_sub _ _
      _ ≤ dist x x' + M * dist x x' :=
          add_le_add ht (hb.trans (mul_le_mul_of_nonneg_left hy hM.le))
      _ ≤ 2 * (M + 1) * dist x x' := by nlinarith
  refine (norm_toLp_le' _ _).trans ?_
  calc _ ≤ dist x x' / s + 2 * dist x x' / s := add_le_add hu hv
    _ = 3 / s * dist x x' := by ring

/-- The chart is Lipschitz (constant `2 s (M + 1)`) on `B(0, R)` when `s R ≤ r`. -/
theorem chart_lipschitz {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r R : ℝ} (hs : 0 < s)
    (hM : 0 < M) (hRs : s * R ≤ r) (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r)) :
    LipschitzOnWith (Real.toNNReal (2 * s * (M + 1))) (chart a Q K b s M)
      (Metric.ball (0 : E n) R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz z' hz'
  rw [Real.coe_toNNReal _ (by positivity)]
  have hmaps : ∀ w ∈ Metric.ball (0 : E n) R, s • (K.symm w).fst ∈ Metric.ball (0 : E (n - 1)) r := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖(K.symm w).fst‖ ≤ s * ‖w‖ :=
          mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le (x := K.symm w)).trans (K.symm.norm_map w).le) hs.le
      _ < s * R := mul_lt_mul_of_pos_left hw hs
      _ ≤ r := hRs
  have hKd : ‖K.symm z - K.symm z'‖ = dist z z' := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, dist_eq_norm]
  have hY : ‖(K.symm z).fst - (K.symm z').fst‖ ≤ dist z z' :=
    hKd ▸ WithLp.norm_fst_le (x := K.symm z - K.symm z')
  have hτ : |(K.symm z).snd - (K.symm z').snd| ≤ dist z z' := by
    have := WithLp.norm_snd_le (x := K.symm z - K.symm z')
    rw [Real.norm_eq_abs, hKd] at this; exact this
  have hb : |b (s • (K.symm z).fst) - b (s • (K.symm z').fst)| ≤ M * (s * dist z z') := by
    have := hbL.dist_le_mul _ (hmaps z hz) _ (hmaps z' hz')
    rw [Real.coe_toNNReal _ hM.le, Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hs.le] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hs.le) hM.le)
  have hd := dist_nonneg (x := z) (y := z')
  simp only [chart]
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    ← WithLp.toLp_sub, Prod.mk_sub_mk]
  have hu : ‖s • (K.symm z).fst - s • (K.symm z').fst‖ ≤ s * dist z z' := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hY hs.le
  have hv : |b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd -
      (b (s • (K.symm z').fst) + s * (M + 1) * (K.symm z').snd)| ≤ s * (2 * M + 1) * dist z z' := by
    have e : b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd -
        (b (s • (K.symm z').fst) + s * (M + 1) * (K.symm z').snd) =
        (b (s • (K.symm z).fst) - b (s • (K.symm z').fst)) +
        s * (M + 1) * ((K.symm z).snd - (K.symm z').snd) := by ring
    rw [e]
    have h2 : |s * (M + 1) * ((K.symm z).snd - (K.symm z').snd)| ≤ s * (M + 1) * dist z z' := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s * (M + 1))]
      exact mul_le_mul_of_nonneg_left hτ (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ M * (s * dist z z') + s * (M + 1) * dist z z' := add_le_add hb h2
      _ = s * (2 * M + 1) * dist z z' := by ring
  refine (norm_toLp_le' _ _).trans ?_
  calc _ ≤ s * dist z z' + s * (2 * M + 1) * dist z z' := add_le_add hu hv
    _ = 2 * s * (M + 1) * dist z z' := by ring

/-- Derivative bound for the chart on `B(0, R)`. -/
theorem chart_fderiv_norm_le {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r R : ℝ} (hs : 0 < s)
    (hM : 0 < M) (hRs : s * R ≤ r) (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    {z : E n} (hz : z ∈ Metric.ball (0 : E n) R) :
    ‖fderiv ℝ (chart a Q K b s M) z‖ ≤ 2 * s * (M + 1) := by
  have h := norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hz)
    (chart_lipschitz a Q K b hs hM hRs hbL)
  rwa [Real.coe_toNNReal _ (by positivity)] at h

/-- Derivative bound for the inverse chart on the open set where the frame base coordinate lies in
`B(0, r)`. -/
theorem chartInv_fderiv_norm_le {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (hs : 0 < s)
    (hM : 0 < M) (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    {x : E n} (hx : (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r) :
    ‖fderiv ℝ (chartInv a Q K b s M) x‖ ≤ 3 / s := by
  have hopen : IsOpen {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := by
    have hc : Continuous fun x : E n => (Q (x - a)).fst :=
      ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
        Q.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
        (continuous_id.sub continuous_const)
    exact Metric.isOpen_ball.preimage hc
  have h := norm_fderiv_le_of_lipschitzOn ℝ (hopen.mem_nhds hx)
    (chartInv_lipschitz a Q K b hs hM hbL)
  rwa [Real.coe_toNNReal _ (by positivity)] at h

/-- The inverse chart is `C¹` on the open set where the frame base coordinate lies in `B(0, r)`. -/
theorem chartInv_contDiffOn {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r)) :
    ContDiffOn ℝ 1 (chartInv a Q K b s M) {x : E n | (Q (x - a)).fst ∈ Metric.ball 0 r} := by
  have hsub : ContDiff ℝ 1 (fun x : E n => x - a) := contDiff_id.sub contDiff_const
  have hfst : ContDiff ℝ 1 (fun x : E n => (Q (x - a)).fst) :=
    ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hsub
  have hsnd : ContDiff ℝ 1 (fun x : E n => (Q (x - a)).snd) :=
    ((WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hsub
  have hb : ContDiffOn ℝ 1 (fun x : E n => b (Q (x - a)).fst)
      {x : E n | (Q (x - a)).fst ∈ Metric.ball 0 r} :=
    hbC.comp hfst.contDiffOn (fun x hx => hx)
  have hpair : ContDiffOn ℝ 1 (fun x : E n => (s⁻¹ • (Q (x - a)).fst,
      ((Q (x - a)).snd - b (Q (x - a)).fst) / (s * (M + 1))))
      {x : E n | (Q (x - a)).fst ∈ Metric.ball 0 r} :=
    (hfst.const_smul s⁻¹).contDiffOn.prodMk ((hsnd.contDiffOn.sub hb).div_const _)
  have hlin : ContDiff ℝ 1 (fun p : E (n - 1) × ℝ => K (WithLp.toLp 2 p)) :=
    (K.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).symm.toContinuousLinearMap).contDiff
  exact hlin.comp_contDiffOn hpair

end PaperFormalization.Internal.GT836V11

end
