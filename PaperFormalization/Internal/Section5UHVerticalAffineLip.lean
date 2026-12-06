module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Section 5 (Lemma 5.5): Lipschitz/Hölder helpers for the vertical affine datum -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4
theorem section5_psi_lipschitz (a b : ℝ) :
    |1 / √(1 + a ^ 2) - 1 / √(1 + b ^ 2)| ≤ |a - b| := by
  set A := √(1 + a ^ 2) with hA
  set B := √(1 + b ^ 2) with hB
  have hA1 : 1 ≤ A := by rw [hA]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg a]
  have hB1 : 1 ≤ B := by rw [hB]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg b]
  have hA2 : A ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have haA : |a| ≤ A := Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
  have hbB : |b| ≤ B := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have h1 : |B - A| ≤ |a - b| := by
    have e : (B - A) * (B + A) = (b - a) * (b + a) := by nlinarith
    have hpos : 0 < B + A := by linarith
    have : |B - A| * (B + A) = |b - a| * |b + a| := by
      rw [← abs_of_pos hpos, ← abs_mul, e, abs_mul]
    have h3 : |b + a| ≤ B + A := (abs_add_le b a).trans (by linarith)
    have h4 : |B - A| * (B + A) ≤ |a - b| * (B + A) := by
      rw [this, abs_sub_comm b a]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    exact le_of_mul_le_mul_right h4 hpos
  have e2 : 1 / A - 1 / B = (B - A) / (A * B) := by field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : 0 < A * B)]
  calc |B - A| / (A * B) ≤ |B - A| := div_le_self (abs_nonneg _) (by nlinarith)
    _ ≤ |a - b| := h1

theorem section5_supNorm_le {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → F} {M : ℝ} (hM : 0 ≤ M)
    (h : Section3.section3SupNorm S f ≤ ENNReal.ofReal M) : ∀ x ∈ S, ‖f x‖ ≤ M := by
  intro x hx
  have : ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal M :=
    le_trans (le_iSup (fun y : S => ENNReal.ofReal ‖f y‖) ⟨x, hx⟩) h
  rwa [ENNReal.ofReal_le_ofReal_iff hM] at this

theorem section5_c2_bounds {d : ℕ} {R : ℝ} {σ : ℝ≥0} (f : Section4.section4C2Graph d R) {M : ℝ}
    (hM : 0 ≤ M) (h : Section4.section4C2HolderNorm σ f = ENNReal.ofReal M) :
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |f.val x| ≤ M) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ f.val x‖ ≤ M) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (fderiv ℝ f.val) x‖ ≤ M) := by
  unfold Section4.section4C2HolderNorm at h
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have := section5_supNorm_le (f := f.val) hM (by
      rw [← h]; exact le_trans (le_trans le_self_add le_self_add) le_self_add) x hx
    rwa [← Real.norm_eq_abs]
  · intro x hx
    have := section5_supNorm_le (f := fderiv ℝ f.val) hM (by
      rw [← h]; exact le_trans (le_trans le_add_self le_self_add) le_self_add) x hx
    exact this
  · intro x hx
    have := section5_supNorm_le (f := fderiv ℝ (fderiv ℝ f.val)) hM (by
      rw [← h]; exact le_trans le_add_self le_self_add) x hx
    exact this


theorem section5_c2_lipschitz {d : ℕ} {R : ℝ} (f : Section4.section4C2Graph d R) {M : ℝ}
    (h1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ f.val x‖ ≤ M)
    (h2 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (fderiv ℝ f.val) x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖f.val x - f.val y‖ ≤ M * ‖x - y‖ ∧ ‖fderiv ℝ f.val x - fderiv ℝ f.val y‖ ≤ M * ‖x - y‖ := by
  intro x hx y hy
  have hcd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ContDiffAt ℝ 2 f.val z :=
    fun z hz => f.property.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hconv := convex_ball (0 : EuclideanSpace ℝ (Fin d)) R
  constructor
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hcd z hz).differentiableAt (by norm_num)) h1 hy hx
    simpa using this
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f.val)
      (fun z hz => ((hcd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      h2 hy hx
    simpa using this

theorem section5_holderWith_of_lipschitz {d : ℕ} {R : ℝ} (hR : 0 < R) {θ : ℝ≥0} (hθ : θ ≤ 1)
    {V : Type*} [NormedAddCommGroup V] {F : EuclideanSpace ℝ (Fin d) → V} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    HolderWith (Real.toNNReal (L * (2 * R) ^ ((1 : ℝ) - θ))) θ
      (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => F x) := by
  intro x y
  have hθ' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hxy : ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ≤ 2 * R := by
    have hx := x.2; have hy := y.2
    rw [mem_ball_zero_iff] at hx hy
    calc ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ + ‖(y : EuclideanSpace ℝ (Fin d))‖ :=
          norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hd : dist x y = ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hkey : ‖F x - F y‖ ≤ L * (2 * R) ^ ((1 : ℝ) - θ) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ) := by
    have h0 := h x x.2 y y.2
    set dd := ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ with hdd
    rcases eq_or_lt_of_le (norm_nonneg ((x : EuclideanSpace ℝ (Fin d)) - y)) with h00 | hpos
    · rw [← hdd] at h00
      have : L * dd = 0 := by rw [← h00]; ring
      have h5 : ‖F x - F y‖ ≤ 0 := by linarith
      exact h5.trans (by positivity)
    · rw [← hdd] at hpos
      have e : dd = dd ^ (θ : ℝ) * dd ^ ((1 : ℝ) - θ) := by
        rw [← Real.rpow_add hpos]; simp
      have h6 : dd ^ ((1 : ℝ) - θ) ≤ (2 * R) ^ ((1 : ℝ) - θ) :=
        Real.rpow_le_rpow hpos.le hxy (by linarith)
      calc ‖F x - F y‖ ≤ L * dd := h0
        _ = L * (dd ^ (θ : ℝ) * dd ^ ((1 : ℝ) - θ)) := by rw [← e]
        _ ≤ L * (dd ^ (θ : ℝ) * (2 * R) ^ ((1 : ℝ) - θ)) := by
            gcongr
        _ = L * (2 * R) ^ ((1 : ℝ) - θ) * dd ^ (θ : ℝ) := by ring
  have hc : (0 : ℝ) ≤ L * (2 * R) ^ ((1 : ℝ) - θ) := by positivity
  have h1 : edist (F x) (F y) = ENNReal.ofReal ‖F x - F y‖ := by rw [edist_dist, dist_eq_norm]
  have h2 : edist x y = ENNReal.ofReal ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ := by
    rw [edist_dist, hd]
  have h3 : ((Real.toNNReal (L * (2 * R) ^ ((1 : ℝ) - θ)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (L * (2 * R) ^ ((1 : ℝ) - θ)) := rfl
  show edist (F x) (F y) ≤ _
  rw [h1, h2, h3, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hkey

theorem section5_nnnorm_eq (u : ℝ) : (‖u‖₊ : ℝ≥0∞) = ENNReal.ofReal |u| := by
  rw [← Real.norm_eq_abs, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg u)]
  rfl

theorem section5_holder_smul_le {X : Type*} [MetricSpace X] {θ : ℝ≥0} (p : X → ℝ) (u N : ℝ)
    (hp : eHolderNorm θ p ≤ ENNReal.ofReal N) :
    eHolderNorm θ (u • p) ≤ ENNReal.ofReal (|u| * N) := by
  rw [eHolderNorm_smul, section5_nnnorm_eq, ENNReal.ofReal_mul (abs_nonneg u)]
  gcongr

theorem section5_holder_combo {X : Type*} [MetricSpace X] {θ : ℝ≥0} (f p q : X → ℝ)
    (c u v K N : ℝ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hf : eHolderNorm θ f ≤ ENNReal.ofReal K) (hp : eHolderNorm θ p ≤ ENNReal.ofReal N)
    (hq : eHolderNorm θ q ≤ ENNReal.ofReal N) :
    eHolderNorm θ (f + (fun _ => c) + u • p + v • q) ≤ ENNReal.ofReal (K + |u| * N + |v| * N) := by
  have h1 := section5_holder_smul_le p u N hp
  have h2 := section5_holder_smul_le q v N hq
  have h3 : eHolderNorm θ (fun _ : X => c) = 0 := eHolderNorm_const X θ c
  have e : ENNReal.ofReal (K + |u| * N + |v| * N) =
      ENNReal.ofReal K + 0 + ENNReal.ofReal (|u| * N) + ENNReal.ofReal (|v| * N) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), add_zero]
  rw [e]
  calc eHolderNorm θ (f + (fun _ => c) + u • p + v • q)
      ≤ eHolderNorm θ (f + (fun _ => c) + u • p) + eHolderNorm θ (v • q) := eHolderNorm_add_le
    _ ≤ (eHolderNorm θ (f + (fun _ => c)) + eHolderNorm θ (u • p)) + eHolderNorm θ (v • q) := by
        gcongr; exact eHolderNorm_add_le
    _ ≤ ((eHolderNorm θ f + eHolderNorm θ (fun _ : X => c)) + eHolderNorm θ (u • p)) +
          eHolderNorm θ (v • q) := by
        gcongr; exact eHolderNorm_add_le
    _ ≤ _ := by rw [h3]; gcongr

end PaperFormalization.Internal
