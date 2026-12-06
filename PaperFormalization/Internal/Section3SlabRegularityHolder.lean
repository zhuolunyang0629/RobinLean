module

public import PaperFormalization.Internal.Section3SlabRegularityRecon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # X2: Hölder estimate of the vertical reconstruction -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabHolder

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

theorem section3_slab_le_rpow {d : ℝ} {β : ℝ≥0} (hβ : β ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ≤ d ^ (β : ℝ) := by
  rcases hd0.eq_or_lt with rfl | hd
  · exact Real.rpow_nonneg le_rfl _
  calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
    _ ≤ d ^ (β : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by exact_mod_cast hβ)

theorem section3_slab_inner_up_hor (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (section3ReflUp Q) (section3SlabHor Q v) = 0 := by
  rw [section3_refl_inner_up, section3SlabHor, LinearIsometryEquiv.apply_symm_apply,
    WithLp.toLp_snd]

/-- The reconstructed vertical coefficient is the vertical component of the reconstruction. -/
theorem section3_slab_recon_inner_up
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B F Gr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V wt : EuclideanSpace ℝ (Fin n) → ℝ} (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (section3ReflUp Q)
        (section3SlabRecon Q A B F (fun z => section3SlabHor Q (Gr z)) V wt z) =
      (V z - inner ℝ (section3ReflUp Q) (A z (section3SlabHor Q (Gr z))) -
        wt z * inner ℝ (section3ReflUp Q) (B z) + inner ℝ (section3ReflUp Q) (F z)) /
      inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q)) := by
  rw [section3SlabRecon, inner_add_right, section3_slab_inner_up_hor, real_inner_smul_right,
    real_inner_self_eq_norm_sq, section3_refl_norm_up]
  ring

/-- Hölder estimate of the reconstruction for a pair at distance `≤ 1`. -/
theorem section3_slab_recon_holder {β : ℝ≥0} (hβ : β ≤ 1) {ν K M W L : ℝ} (hν : 0 < ν)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B F Gr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V wt : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hd : dist x y ≤ 1) (hAy : ‖A y‖ ≤ K)
    (hax : ν ≤ inner ℝ (section3ReflUp Q) (A x (section3ReflUp Q)))
    (hay : ν ≤ inner ℝ (section3ReflUp Q) (A y (section3ReflUp Q)))
    (hAl : ‖A x - A y‖ ≤ K * dist x y) (hBx : ‖B x‖ ≤ K) (hBl : ‖B x - B y‖ ≤ K * dist x y)
    (hFl : ‖F x - F y‖ ≤ L * dist x y ^ (β : ℝ)) (hGx : ‖Gr x‖ ≤ M)
    (hHl : ‖(Q (Gr x)).fst - (Q (Gr y)).fst‖ ≤ M * dist x y ^ (β : ℝ))
    (hVl : |V x - V y| ≤ M * dist x y ^ (β : ℝ)) (hwl : |wt x - wt y| ≤ M * dist x y)
    (hwy : |wt y| ≤ W)
    (hry : ‖section3SlabRecon Q A B F (fun z => section3SlabHor Q (Gr z)) V wt y‖ ≤ M) :
    ‖section3SlabRecon Q A B F (fun z => section3SlabHor Q (Gr z)) V wt x -
        section3SlabRecon Q A B F (fun z => section3SlabHor Q (Gr z)) V wt y‖ ≤
      (M + (M + 4 * K * M + K * W + L) / ν + M * K / ν) * dist x y ^ (β : ℝ) := by
  set e := section3ReflUp Q with he
  set d := dist x y with hd'
  have hd0 : 0 ≤ d := dist_nonneg
  have hdβ : d ≤ d ^ (β : ℝ) := section3_slab_le_rpow hβ hd0 hd
  have hdβ0 : 0 ≤ d ^ (β : ℝ) := Real.rpow_nonneg hd0 _
  have hW : 0 ≤ W := (abs_nonneg _).trans hwy
  have hL : 0 ≤ L * d ^ (β : ℝ) := (norm_nonneg _).trans hFl
  have he1 : ‖e‖ = 1 := section3_refl_norm_up Q
  set H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => section3SlabHor Q (Gr z) with hH
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ e (A z e) with ha
  set p : EuclideanSpace ℝ (Fin n) → ℝ := fun z => V z - inner ℝ e (A z (H z)) -
    wt z * inner ℝ e (B z) + inner ℝ e (F z) with hp
  have hrec : ∀ z, section3SlabRecon Q A B F H V wt z = H z + (p z / a z) • e := fun z => rfl
  have hax0 : 0 < a x := hν.trans_le hax
  have hsy : |p y / a y| ≤ M := by
    have h1 := section3_slab_recon_inner_up Q (A := A) (B := B) (F := F) (Gr := Gr) (V := V)
      (wt := wt) y
    have h2 : |inner ℝ e (section3SlabRecon Q A B F H V wt y)| ≤ M :=
      (abs_real_inner_le_norm _ _).trans (by rw [he1, one_mul]; exact hry)
    rw [← he] at h1
    rw [h1] at h2
    exact h2
  have hHx : ‖H x‖ ≤ M := by
    rw [hH, section3_slab_norm_hor]
    exact (section3_slab_norm_fst_le Q _).trans hGx
  have hHl' : ‖H x - H y‖ ≤ M * d ^ (β : ℝ) := by
    rw [hH, section3_slab_norm_hor_sub]
    exact hHl
  have hda : |a x - a y| ≤ K * d := by
    have : a x - a y = inner ℝ e ((A x - A y) e) := by
      simp only [ha, ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [this]
    calc |inner ℝ e ((A x - A y) e)| ≤ ‖e‖ * ‖(A x - A y) e‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e‖ * (‖A x - A y‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖A x - A y‖ := by rw [he1]; ring
      _ ≤ K * d := hAl
  have hAH : |inner ℝ e (A x (H x)) - inner ℝ e (A y (H y))| ≤ K * d * M + K * (M * d ^ (β : ℝ)) := by
    have : inner ℝ e (A x (H x)) - inner ℝ e (A y (H y)) =
        inner ℝ e ((A x - A y) (H x)) + inner ℝ e (A y (H x - H y)) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub, inner_sub_right]
      ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · calc |inner ℝ e ((A x - A y) (H x))| ≤ ‖e‖ * ‖(A x - A y) (H x)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e‖ * (‖A x - A y‖ * ‖H x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 1 * (K * d * M) := by
            rw [he1]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hAl hHx (norm_nonneg _)
              (by positivity)) zero_le_one
        _ = K * d * M := one_mul _
    · calc |inner ℝ e (A y (H x - H y))| ≤ ‖e‖ * ‖A y (H x - H y)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e‖ * (‖A y‖ * ‖H x - H y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 1 * (K * (M * d ^ (β : ℝ))) := by
            rw [he1]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hAy hHl' (norm_nonneg _) hK) zero_le_one
        _ = K * (M * d ^ (β : ℝ)) := one_mul _
  have hwB : |wt x * inner ℝ e (B x) - wt y * inner ℝ e (B y)| ≤ M * d * K + W * (K * d) := by
    have : wt x * inner ℝ e (B x) - wt y * inner ℝ e (B y) =
        (wt x - wt y) * inner ℝ e (B x) + wt y * inner ℝ e (B x - B y) := by
      rw [inner_sub_right]
      ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul hwl ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [he1, one_mul]
      exact hBx
    · rw [abs_mul]
      refine mul_le_mul hwy ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) hW
      rw [he1, one_mul]
      exact hBl
  have hFe : |inner ℝ e (F x) - inner ℝ e (F y)| ≤ L * d ^ (β : ℝ) := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [he1, one_mul]; exact hFl)
  have hdp : |p x - p y| ≤ (M + 4 * K * M + K * W + L) * d ^ (β : ℝ) := by
    have : p x - p y = (V x - V y) - (inner ℝ e (A x (H x)) - inner ℝ e (A y (H y))) -
        (wt x * inner ℝ e (B x) - wt y * inner ℝ e (B y)) +
        (inner ℝ e (F x) - inner ℝ e (F y)) := by
      simp only [hp]
      ring
    rw [this]
    have h1 := abs_sub (V x - V y - (inner ℝ e (A x (H x)) - inner ℝ e (A y (H y))))
      (wt x * inner ℝ e (B x) - wt y * inner ℝ e (B y))
    have h2 := abs_sub (V x - V y) (inner ℝ e (A x (H x)) - inner ℝ e (A y (H y)))
    have h3 := abs_add_le (V x - V y - (inner ℝ e (A x (H x)) - inner ℝ e (A y (H y))) -
      (wt x * inner ℝ e (B x) - wt y * inner ℝ e (B y))) (inner ℝ e (F x) - inner ℝ e (F y))
    have hKMd : K * M * d ≤ K * M * d ^ (β : ℝ) :=
      mul_le_mul_of_nonneg_left hdβ (mul_nonneg hK hM)
    have hKWd : K * W * d ≤ K * W * d ^ (β : ℝ) :=
      mul_le_mul_of_nonneg_left hdβ (mul_nonneg hK hW)
    linarith [hVl, hAH, hwB, hFe, mul_nonneg (mul_nonneg hK hM) hdβ0]
  have hay0 : a y ≠ 0 := (hν.trans_le hay).ne'
  have hsplit : p x / a x - p y / a y = ((p x - p y) - (p y / a y) * (a x - a y)) / a x := by
    field_simp
    ring
  have hds : |p x / a x - p y / a y| ≤ ((M + 4 * K * M + K * W + L) / ν + M * K / ν) *
      d ^ (β : ℝ) := by
    rw [hsplit, abs_div, abs_of_pos hax0]
    have hnum : |(p x - p y) - (p y / a y) * (a x - a y)| ≤
        (M + 4 * K * M + K * W + L) * d ^ (β : ℝ) + M * K * d ^ (β : ℝ) := by
      refine (abs_sub _ _).trans (add_le_add hdp ?_)
      rw [abs_mul]
      calc |p y / a y| * |a x - a y| ≤ M * (K * d) :=
            mul_le_mul hsy hda (abs_nonneg _) hM
        _ ≤ M * K * d ^ (β : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hdβ (mul_nonneg hM hK)
    calc |(p x - p y) - (p y / a y) * (a x - a y)| / a x
        ≤ ((M + 4 * K * M + K * W + L) * d ^ (β : ℝ) + M * K * d ^ (β : ℝ)) / ν :=
          div_le_div₀ ((abs_nonneg _).trans hnum) hnum hν hax
      _ = _ := by ring
  rw [hrec, hrec]
  have hdiff : H x + (p x / a x) • e - (H y + (p y / a y) • e) =
      (H x - H y) + (p x / a x - p y / a y) • e := by
    rw [sub_smul]
    abel
  rw [hdiff]
  calc ‖(H x - H y) + (p x / a x - p y / a y) • e‖
      ≤ ‖H x - H y‖ + ‖(p x / a x - p y / a y) • e‖ := norm_add_le _ _
    _ = ‖H x - H y‖ + |p x / a x - p y / a y| := by
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs]
    _ ≤ M * d ^ (β : ℝ) + ((M + 4 * K * M + K * W + L) / ν + M * K / ν) * d ^ (β : ℝ) :=
        add_le_add hHl' hds
    _ = _ := by ring

end SlabHolder

end PaperFormalization.Internal

end
