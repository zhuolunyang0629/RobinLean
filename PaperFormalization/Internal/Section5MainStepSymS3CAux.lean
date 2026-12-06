module

public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! # Theorems 1.1/1.5: datum-patch and arithmetic helpers

The datum patch `ball 0 R ∩ closedBall ξ (4r)` of a centre with `‖ξ‖ < R/16` lies in `ball 0 (R/2)`
and has diameter `≤ 8r`; a `K`-Lipschitz datum there has `θ`-Hölder seminorm `≤ K (8r)^{1-θ}`, so
`r^θ G ≤ 16 K r`; the two S3 bounds then become `C (m/r + K)`. -/

set_option autoImplicit false

public section

open Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- A `K`-Lipschitz function on a set of diameter `≤ D` has `θ`-Hölder seminorm `≤ K D^{1-θ}`. -/
theorem section5_s3c_holder_of_lip {d : ℕ} {θ : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hθ1 : (θ : ℝ) ≤ 1)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    section3HolderSeminorm θ S f ≤ ENNReal.ofReal (K * D ^ (1 - (θ : ℝ))) := by
  unfold section3HolderSeminorm
  have hC : 0 ≤ K * D ^ (1 - (θ : ℝ)) := mul_nonneg hK (Real.rpow_nonneg hD _)
  have hH : HolderWith (Real.toNNReal (K * D ^ (1 - (θ : ℝ)))) θ (fun x : S => f x) := by
    intro x y
    dsimp only
    rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) θ.coe_nonneg]
    have hc : ((Real.toNNReal (K * D ^ (1 - (θ : ℝ))) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (K * D ^ (1 - (θ : ℝ))) := rfl
    rw [hc, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hlip x x.2 y y.2
    have h2 := hdiam x x.2 y y.2
    have e : ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ =
        ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (1 - (θ : ℝ)) *
          ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ) := by
      rw [← Real.rpow_add' (norm_nonneg ((x : EuclideanSpace ℝ (Fin d)) - y))
        (show (1 - (θ : ℝ)) + (θ : ℝ) ≠ 0 by norm_num), sub_add_cancel, Real.rpow_one]
    have h3 : ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (1 - (θ : ℝ)) ≤ D ^ (1 - (θ : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)
    have h4 : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ) :=
      Real.rpow_nonneg (norm_nonneg _) _
    calc |f x - f y| ≤ K * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ := h1
      _ = K * (‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (1 - (θ : ℝ)) *
            ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ)) := by rw [← e]
      _ ≤ K * (D ^ (1 - (θ : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ)) := by gcongr
      _ = K * D ^ (1 - (θ : ℝ)) * ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ (θ : ℝ) := by ring
  exact hH.eHolderNorm_le

/-- The datum patch of a small centre: inside `ball 0 (R/2)`, diameter `≤ 8r`. -/
theorem section5_s3c_patch {d : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R ^ 2 / 16)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ < R / 16) :
    (∀ x ∈ section3DatumPatch R ξ (4 * section3Scale ε ξ),
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) ∧
    (∀ x ∈ section3DatumPatch R ξ (4 * section3Scale ε ξ),
      ∀ y ∈ section3DatumPatch R ξ (4 * section3Scale ε ξ), ‖x - y‖ ≤ 8 * section3Scale ε ξ) := by
  have hξ0 := norm_nonneg ξ
  have h4r : 4 * section3Scale ε ξ = Real.sqrt (ε + ‖ξ‖ ^ 2) := by unfold section3Scale; ring
  have hD : ε + ‖ξ‖ ^ 2 < (7 * R / 16) ^ 2 := by
    nlinarith [mul_self_lt_mul_self hξ0 hξ]
  have hs : Real.sqrt (ε + ‖ξ‖ ^ 2) < 7 * R / 16 :=
    (Real.sqrt_lt' (by positivity)).2 hD
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hx2 : dist x ξ ≤ 4 * section3Scale ε ξ := hx.2
    rw [mem_ball_zero_iff]
    rw [dist_eq_norm] at hx2
    have := norm_le_norm_add_norm_sub' x ξ
    linarith
  · have hx2 : dist x ξ ≤ 4 * section3Scale ε ξ := hx.2
    have hy2 : dist y ξ ≤ 4 * section3Scale ε ξ := hy.2
    rw [dist_eq_norm] at hx2 hy2
    have := norm_sub_le_norm_sub_add_norm_sub x ξ y
    rw [norm_sub_rev ξ y] at this
    linarith

/-- `r^θ · 2K(8r)^{1-θ} ≤ 16 K r`. -/
theorem section5_s3c_G_arith {r K θ : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) :
    r ^ θ * (2 * (K * (8 * r) ^ (1 - θ))) ≤ 16 * K * r := by
  have e1 : (8 * r) ^ (1 - θ) = (8 : ℝ) ^ (1 - θ) * r ^ (1 - θ) :=
    Real.mul_rpow (by norm_num) hr.le
  have e2 : r ^ θ * r ^ (1 - θ) = r := by
    rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
  have h8 : (8 : ℝ) ^ (1 - θ) ≤ 8 := by
    calc (8 : ℝ) ^ (1 - θ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := Real.rpow_one 8
  calc r ^ θ * (2 * (K * (8 * r) ^ (1 - θ))) = 2 * K * (8 : ℝ) ^ (1 - θ) * (r ^ θ * r ^ (1 - θ)) := by
        rw [e1]; ring
    _ = 2 * K * (8 : ℝ) ^ (1 - θ) * r := by rw [e2]
    _ ≤ 2 * K * 8 * r := by gcongr
    _ = 16 * K * r := by ring

/-- The first S3 bound in the form `16 C (m/r + K)`. -/
theorem section5_s3c_first_arith {G C m r X K : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) (hr : 0 < r)
    (hX : X ≤ 16 * K * r) (hG : G ≤ C * (m + X) / r) : G ≤ 16 * C * (m / r + K) := by
  have h1 : C * (m + X) / r ≤ C * (m + 16 * K * r) / r := by gcongr
  have e : C * (m + 16 * K * r) / r = C * (m / r) + 16 * C * K := by
    field_simp
  have hmr : 0 ≤ C * (m / r) := mul_nonneg hC (div_nonneg hm hr.le)
  calc G ≤ C * (m + 16 * K * r) / r := hG.trans h1
    _ = C * (m / r) + 16 * C * K := e
    _ ≤ 16 * (C * (m / r)) + 16 * C * K := by linarith
    _ = 16 * C * (m / r + K) := by ring

/-- The second S3 bound in the form `17 C (m/r + K)`. -/
theorem section5_s3c_second_arith {G C m r X K : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) (hr : 0 < r)
    (hX : X ≤ 16 * K * r) (hG : G ≤ C * (2 * m + X + r * K) / r) : G ≤ 17 * C * (m / r + K) := by
  have h1 : C * (2 * m + X + r * K) / r ≤ C * (2 * m + 16 * K * r + r * K) / r := by gcongr
  have e : C * (2 * m + 16 * K * r + r * K) / r = 2 * (C * (m / r)) + 17 * C * K := by
    field_simp; ring
  have hmr : 0 ≤ C * (m / r) := mul_nonneg hC (div_nonneg hm hr.le)
  calc G ≤ C * (2 * m + 16 * K * r + r * K) / r := hG.trans h1
    _ = 2 * (C * (m / r)) + 17 * C * K := e
    _ ≤ 17 * (C * (m / r)) + 17 * C * K := by linarith
    _ = 17 * C * (m / r + K) := by ring

end PaperFormalization.Internal

end
