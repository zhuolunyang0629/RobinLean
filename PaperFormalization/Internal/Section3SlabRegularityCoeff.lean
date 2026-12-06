module

public import PaperFormalization.Internal.Section3SlabRegularityFold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # X2: folded coefficient fields and their pointwise bounds -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabCoeff

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

open scoped Classical in
/-- Folded operator field: conjugated by the flip where the fold lands in the open slab, and
`m • id` on the (null) rest. -/
@[expose] noncomputable def section3SlabFoldA (r m : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  if section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r then
    ((section3SlabIso Q r z).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      ((A (section3ReflFold Q r z)).comp ((section3SlabIso Q r z).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
  else m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

open scoped Classical in
/-- Folded vector field (vertical component odd), zero off the folded slab. -/
@[expose] noncomputable def section3SlabFoldV (r : ℝ) (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r then
    section3SlabIso Q r z (B (section3ReflFold Q r z)) else 0

open scoped Classical in
/-- Folded scalar field (even), zero off the folded slab. -/
@[expose] noncomputable def section3SlabFoldS (r : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r then c (section3ReflFold Q r z) else 0

theorem section3_slab_foldA_apply {r m : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hz : section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r)
    (v : EuclideanSpace ℝ (Fin n)) :
    section3SlabFoldA Q r m A z v =
      section3SlabIso Q r z (A (section3ReflFold Q r z) (section3SlabIso Q r z v)) := by
  rw [section3SlabFoldA, if_pos hz]
  rfl

theorem section3_slab_foldA_bound {r ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA : ∀ z ∈ section3ReflBox Q 2 0 r, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖section3SlabFoldA Q r (min ν K) A z‖ ≤ K ∧
      ∀ v, min ν K * ‖v‖ ^ 2 ≤ inner ℝ (section3SlabFoldA Q r (min ν K) A z v) v := by
  have hm0 : 0 ≤ min ν K := le_min hν.le hK.le
  by_cases hz : section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r
  · obtain ⟨h1, h2⟩ := hA _ hz
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ hK.le (fun v => ?_), fun v => ?_⟩
    · rw [section3_slab_foldA_apply Q hz, LinearIsometryEquiv.norm_map]
      calc ‖A (section3ReflFold Q r z) (section3SlabIso Q r z v)‖
          ≤ ‖A (section3ReflFold Q r z)‖ * ‖section3SlabIso Q r z v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖v‖ := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [section3_slab_foldA_apply Q hz]
      set I := section3SlabIso Q r z
      have hv : v = I (I v) := (section3_slab_slabIso_iso Q r z v).symm
      have hin : inner ℝ (I (A (section3ReflFold Q r z) (I v))) v =
          inner ℝ (A (section3ReflFold Q r z) (I v)) (I v) := by
        calc inner ℝ (I (A (section3ReflFold Q r z) (I v))) v
            = inner ℝ (I (A (section3ReflFold Q r z) (I v))) (I (I v)) :=
              congrArg (inner ℝ (I (A (section3ReflFold Q r z) (I v)))) hv
          _ = _ := LinearIsometryEquiv.inner_map_map I _ _
      rw [hin]
      calc min ν K * ‖v‖ ^ 2 ≤ ν * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ν * ‖I v‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ _ := h2 _
  · have happ : section3SlabFoldA Q r (min ν K) A z =
        min ν K • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [section3SlabFoldA, if_neg hz]
    rw [happ]
    refine ⟨?_, fun v => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ hK.le (fun v => ?_)
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg hm0]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]

theorem section3_slab_foldV_bound {r K : ℝ} (hK : 0 ≤ K)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hB : ∀ z ∈ section3ReflBox Q 2 0 r, ‖B z‖ ≤ K) (z : EuclideanSpace ℝ (Fin n)) :
    ‖section3SlabFoldV Q r B z‖ ≤ K := by
  unfold section3SlabFoldV
  split_ifs with hz
  · rw [LinearIsometryEquiv.norm_map]
    exact hB _ hz
  · rw [norm_zero]
    exact hK

theorem section3_slab_foldS_bound {r K : ℝ} (hK : 0 ≤ K) {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ∀ z ∈ section3ReflBox Q 2 0 r, |c z| ≤ K) (z : EuclideanSpace ℝ (Fin n)) :
    |section3SlabFoldS Q r c z| ≤ K := by
  unfold section3SlabFoldS
  split_ifs with hz
  · exact hc _ hz
  · rw [abs_zero]
    exact hK

theorem section3_slab_iso_eq_of_snd {r : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : (Q x).snd = (Q y).snd) : section3SlabIso Q r x = section3SlabIso Q r y := by
  simp only [section3SlabIso, section3SlabParity, h]

/-- `d ≤ 2 d^β` for `0 ≤ d ≤ 2`, `β ≤ 1`. -/
theorem section3_slab_le_two_rpow {d : ℝ} {β : ℝ≥0} (hβ : β ≤ 1) (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    d ≤ 2 * d ^ (β : ℝ) := by
  rcases hd0.eq_or_lt with rfl | hd
  · positivity
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := NNReal.coe_nonneg β
  have hb : (0 : ℝ) ≤ 1 - (β : ℝ) := by
    have : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
    linarith
  have hsplit : d = d ^ (β : ℝ) * d ^ (1 - (β : ℝ)) := by
    rw [← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
  have h1 : d ^ (1 - (β : ℝ)) ≤ 2 := by
    calc d ^ (1 - (β : ℝ)) ≤ 2 ^ (1 - (β : ℝ)) := Real.rpow_le_rpow hd0 hd2 hb
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  calc d = d ^ (β : ℝ) * d ^ (1 - (β : ℝ)) := hsplit
    _ ≤ d ^ (β : ℝ) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * d ^ (β : ℝ) := mul_comm _ _

theorem section3_slab_foldA_holder {r m K : ℝ} (hK : 0 ≤ K) {β : ℝ≥0} (hβ : β ≤ 1)
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hA : ∀ z ∈ section3ReflBox Q 2 0 r, ∀ y ∈ section3ReflBox Q 2 0 r,
      ‖A z - A y‖ ≤ K * ‖z - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : (Q x).snd = (Q y).snd) (hx : ‖(Q x).fst‖ < 2)
    (hy : ‖(Q y).fst‖ < 2) (hd : dist x y ≤ 2) :
    ‖section3SlabFoldA Q r m A x - section3SlabFoldA Q r m A y‖ ≤
      2 * K * dist x y ^ (β : ℝ) := by
  have hiso := section3_slab_iso_eq_of_snd Q (r := r) hxy
  by_cases hfx : section3ReflFold Q r x ∈ section3ReflBox Q 2 0 r
  · have hfy : section3ReflFold Q r y ∈ section3ReflBox Q 2 0 r :=
      (section3_slab_fold_mem_iff Q hxy hx hy).1 hfx
    have hL : ‖A (section3ReflFold Q r x) - A (section3ReflFold Q r y)‖ ≤ K * dist x y := by
      rw [dist_eq_norm, ← section3_slab_fold_sub Q r hxy]
      exact hA _ hfx _ hfy
    have hop : ‖section3SlabFoldA Q r m A x - section3SlabFoldA Q r m A y‖ ≤ K * dist x y := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
      rw [ContinuousLinearMap.sub_apply, section3_slab_foldA_apply Q hfx,
        section3_slab_foldA_apply Q hfy, hiso, ← map_sub, LinearIsometryEquiv.norm_map,
        ← ContinuousLinearMap.sub_apply]
      calc ‖(A (section3ReflFold Q r x) - A (section3ReflFold Q r y)) (section3SlabIso Q r y v)‖
          ≤ ‖A (section3ReflFold Q r x) - A (section3ReflFold Q r y)‖ *
              ‖section3SlabIso Q r y v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * dist x y * ‖v‖ := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    calc _ ≤ K * dist x y := hop
      _ ≤ K * (2 * dist x y ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left (section3_slab_le_two_rpow hβ dist_nonneg hd) hK
      _ = 2 * K * dist x y ^ (β : ℝ) := by ring
  · have hfy : section3ReflFold Q r y ∉ section3ReflBox Q 2 0 r :=
      fun h => hfx ((section3_slab_fold_mem_iff Q hxy hx hy).2 h)
    rw [section3SlabFoldA, section3SlabFoldA, if_neg hfx, if_neg hfy, sub_self, norm_zero]
    positivity

theorem section3_slab_foldV_lip {r K : ℝ} (hK : 0 ≤ K) {β : ℝ≥0} (hβ : β ≤ 1)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hB : ∀ z ∈ section3ReflBox Q 2 0 r, ∀ y ∈ section3ReflBox Q 2 0 r,
      ‖B z - B y‖ ≤ K * ‖z - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : (Q x).snd = (Q y).snd) (hx : ‖(Q x).fst‖ < 2)
    (hy : ‖(Q y).fst‖ < 2) (hd : dist x y ≤ 2) :
    ‖section3SlabFoldV Q r B x - section3SlabFoldV Q r B y‖ ≤ 2 * K * dist x y ^ (β : ℝ) := by
  have hiso := section3_slab_iso_eq_of_snd Q (r := r) hxy
  by_cases hfx : section3ReflFold Q r x ∈ section3ReflBox Q 2 0 r
  · have hfy : section3ReflFold Q r y ∈ section3ReflBox Q 2 0 r :=
      (section3_slab_fold_mem_iff Q hxy hx hy).1 hfx
    rw [section3SlabFoldV, section3SlabFoldV, if_pos hfx, if_pos hfy, hiso, ← map_sub,
      LinearIsometryEquiv.norm_map]
    calc _ ≤ K * ‖section3ReflFold Q r x - section3ReflFold Q r y‖ := hB _ hfx _ hfy
      _ = K * dist x y := by rw [section3_slab_fold_sub Q r hxy, dist_eq_norm]
      _ ≤ K * (2 * dist x y ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left (section3_slab_le_two_rpow hβ dist_nonneg hd) hK
      _ = 2 * K * dist x y ^ (β : ℝ) := by ring
  · have hfy : section3ReflFold Q r y ∉ section3ReflBox Q 2 0 r :=
      fun h => hfx ((section3_slab_fold_mem_iff Q hxy hx hy).2 h)
    rw [section3SlabFoldV, section3SlabFoldV, if_neg hfx, if_neg hfy, sub_self, norm_zero]
    positivity

theorem section3_slab_foldV_holder {r L : ℝ} (hL : 0 ≤ L) {β : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ z ∈ section3ReflBox Q 2 0 r, ∀ y ∈ section3ReflBox Q 2 0 r,
      ‖F z - F y‖ ≤ L * dist z y ^ (β : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : (Q x).snd = (Q y).snd) (hx : ‖(Q x).fst‖ < 2)
    (hy : ‖(Q y).fst‖ < 2) :
    ‖section3SlabFoldV Q r F x - section3SlabFoldV Q r F y‖ ≤ L * dist x y ^ (β : ℝ) := by
  have hiso := section3_slab_iso_eq_of_snd Q (r := r) hxy
  by_cases hfx : section3ReflFold Q r x ∈ section3ReflBox Q 2 0 r
  · have hfy : section3ReflFold Q r y ∈ section3ReflBox Q 2 0 r :=
      (section3_slab_fold_mem_iff Q hxy hx hy).1 hfx
    rw [section3SlabFoldV, section3SlabFoldV, if_pos hfx, if_pos hfy, hiso, ← map_sub,
      LinearIsometryEquiv.norm_map]
    calc _ ≤ L * dist (section3ReflFold Q r x) (section3ReflFold Q r y) ^ (β : ℝ) :=
          hF _ hfx _ hfy
      _ = L * dist x y ^ (β : ℝ) := by
          rw [dist_eq_norm, dist_eq_norm, section3_slab_fold_sub Q r hxy]
  · have hfy : section3ReflFold Q r y ∉ section3ReflBox Q 2 0 r :=
      fun h => hfx ((section3_slab_fold_mem_iff Q hxy hx hy).2 h)
    rw [section3SlabFoldV, section3SlabFoldV, if_neg hfx, if_neg hfy, sub_self, norm_zero]
    positivity

end SlabCoeff

end PaperFormalization.Internal

end
