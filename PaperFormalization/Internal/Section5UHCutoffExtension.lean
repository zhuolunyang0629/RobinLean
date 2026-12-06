module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-! A compactly supported C¹ cutoff extension with Lipschitz derivative (used by the datum bridge lemma). -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lipschitz estimate of the derivative of a cutoff product near a point of the cutoff support. -/
theorem section5_cutoff_deriv_local {χ f : E → ℝ} {O : Set E} {x y : E}
    (hχ : ContDiff ℝ 2 χ) (hχ1 : ∀ z, ‖χ z‖ ≤ 1)
    (hfd : ∀ z ∈ O, DifferentiableAt ℝ f z)
    (B : Set E) (hB : ∀ z ∈ B, z ∈ O) (hBc : Convex ℝ B) (hx : x ∈ B) (hy : y ∈ B)
    (K Lχ Lχ' Mχ' M₂ : ℝ) 
    (hK : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖)
    (hLχ : ‖χ x - χ y‖ ≤ Lχ * ‖x - y‖)
    (hLχ' : ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ Lχ' * ‖x - y‖)
    (hMχ' : ‖fderiv ℝ χ y‖ ≤ Mχ')
    (hM₂f : ∀ z ∈ B, ‖f z‖ ≤ M₂) (hM₂d : ∀ z ∈ B, ‖fderiv ℝ f z‖ ≤ M₂)
    (hM₂y : ‖fderiv ℝ f y‖ ≤ M₂) :
    ‖(χ x • fderiv ℝ f x + f x • fderiv ℝ χ x) - (χ y • fderiv ℝ f y + f y • fderiv ℝ χ y)‖
      ≤ (K + Lχ * M₂ + M₂ * Lχ' + M₂ * Mχ') * ‖x - y‖ := by
  have hfxy : ‖f x - f y‖ ≤ M₂ * ‖x - y‖ := by
    have := hBc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hfd z (hB z hz)) hM₂d hx hy
    rw [norm_sub_rev (f y), norm_sub_rev y x] at this
    exact this
  have e : (χ x • fderiv ℝ f x + f x • fderiv ℝ χ x) - (χ y • fderiv ℝ f y + f y • fderiv ℝ χ y)
      = χ x • (fderiv ℝ f x - fderiv ℝ f y) + (χ x - χ y) • fderiv ℝ f y
        + f x • (fderiv ℝ χ x - fderiv ℝ χ y) + (f x - f y) • fderiv ℝ χ y := by
    simp only [smul_sub, sub_smul]; abel
  rw [e]
  have h1 : ‖χ x • (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ K * ‖x - y‖ := by
    rw [norm_smul]
    calc ‖χ x‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 1 * (K * ‖x - y‖) :=
          mul_le_mul (hχ1 x) hK (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(χ x - χ y) • fderiv ℝ f y‖ ≤ Lχ * M₂ * ‖x - y‖ := by
    rw [norm_smul]
    calc ‖χ x - χ y‖ * ‖fderiv ℝ f y‖ ≤ (Lχ * ‖x - y‖) * M₂ :=
          mul_le_mul hLχ hM₂y (norm_nonneg _) (le_trans (norm_nonneg _) hLχ)
      _ = _ := by ring
  have h3 : ‖f x • (fderiv ℝ χ x - fderiv ℝ χ y)‖ ≤ M₂ * Lχ' * ‖x - y‖ := by
    rw [norm_smul]
    calc ‖f x‖ * ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ M₂ * (Lχ' * ‖x - y‖) :=
          mul_le_mul (hM₂f x hx) hLχ' (norm_nonneg _) (le_trans (norm_nonneg _) (hM₂f x hx))
      _ = _ := by ring
  have h4 : ‖(f x - f y) • fderiv ℝ χ y‖ ≤ M₂ * Mχ' * ‖x - y‖ := by
    rw [norm_smul]
    calc ‖f x - f y‖ * ‖fderiv ℝ χ y‖ ≤ (M₂ * ‖x - y‖) * Mχ' :=
          mul_le_mul hfxy hMχ' (norm_nonneg _) (le_trans (norm_nonneg _) hfxy)
      _ = _ := by ring
  have key : ∀ a b c d : E →L[ℝ] ℝ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    have := norm_add_le (a + b + c) d
    have := norm_add_le (a + b) c
    have := norm_add_le a b
    linarith
  refine (key _ _ _ _).trans ?_
  nlinarith [h1, h2, h3, h4]

theorem section5_cutoff_extension (S O : Set E) (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (f : E → ℝ) (hf : ContDiffOn ℝ 1 f O) (K : ℝ≥0) (hK : LipschitzOnWith K (fderiv ℝ f) O) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ Set.EqOn F f S ∧ (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M ∧ ‖fderiv ℝ F x‖ ≤ M) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ F) := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hS.exists_cthickening_subset_open hO hSO
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hC2 : IsCompact (cthickening δ₀ S) := hS.cthickening
  have hCδ : cthickening δ S ⊆ cthickening δ₀ S := cthickening_mono (by linarith) S
  obtain ⟨χ, hχ, hrange, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) (E := E)
    (isOpen_thickening (δ := δ) (E := S)) hS.isClosed (self_subset_thickening hδ S)
  have hts : tsupport χ ⊆ cthickening δ S := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ S
  have hcs : HasCompactSupport χ := hC2.of_isClosed_subset (isClosed_tsupport χ) (hts.trans hCδ)
  have hχ1 : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    have := hrange (Set.mem_range_self z)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hχ1' : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hnotO : ∀ z, z ∉ O → z ∉ tsupport χ := fun z hz hz' => hz (hsub (hCδ (hts hz')))
  have hfc : ∀ z ∈ O, ContDiffAt ℝ 1 f z := fun z hz => hf.contDiffAt (hO.mem_nhds hz)
  have hzero : ∀ z, z ∉ tsupport χ → (fun x => χ x * f x) =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    simp [hw]
  have hF : ContDiff ℝ 1 (fun x => χ x * f x) := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ O
    · exact hχ1'.contDiffAt.mul (hfc z hz)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hzero z (hnotO z hz))
  have hFd : ∀ z ∉ tsupport χ, fderiv ℝ (fun x => χ x * f x) z = 0 := fun z hz => by
    rw [(hzero z hz).fderiv_eq]; simp
  have hFd' : ∀ z ∈ O, fderiv ℝ (fun x => χ x * f x) z = χ z • fderiv ℝ f z + f z • fderiv ℝ χ z :=
    fun z hz => fderiv_mul (hχ1'.differentiable (by norm_num) z) ((hfc z hz).differentiableAt (by norm_num))
  have hFcs : HasCompactSupport (fun x => χ x * f x) := hcs.mul_right (f := χ) (f' := f)
  obtain ⟨M₁, hM₁⟩ := hFcs.exists_bound_of_continuous hF.continuous
  obtain ⟨M₃, hM₃⟩ := (hFcs.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv (by norm_num))
  refine ⟨fun x => χ x * f x, hF, fun z hz => by simp [(h1 z).1 hz],
    ⟨max M₁ M₃, fun x => ⟨(hM₁ x).trans (le_max_left _ _), (hM₃ x).trans (le_max_right _ _)⟩⟩, ?_⟩
  obtain ⟨Lχ, hLχ⟩ := hχ1'.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨Lχ', hLχ'⟩ := (hχ.fderiv_right (m := 1) (by norm_num)).lipschitzWith_of_hasCompactSupport
    (hcs.fderiv ℝ) one_ne_zero
  obtain ⟨Mχ', hMχ'⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by norm_num))
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, ∀ z ∈ cthickening δ₀ S, ‖f z‖ ≤ M₂ ∧ ‖fderiv ℝ f z‖ ≤ M₂ := by
    obtain ⟨a, ha⟩ := hC2.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
    obtain ⟨b, hb⟩ := hC2.exists_bound_of_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsub)
    exact ⟨max a b, fun z hz => ⟨(ha z hz).trans (le_max_left _ _), (hb z hz).trans (le_max_right _ _)⟩⟩
  set L₁ : ℝ := K + Lχ * M₂ + M₂ * Lχ' + M₂ * Mχ' with hL₁
  have key : ∀ x y, x ∈ tsupport χ → dist x y < δ →
      ‖fderiv ℝ (fun x => χ x * f x) x - fderiv ℝ (fun x => χ x * f x) y‖ ≤ L₁ * ‖x - y‖ := by
    intro x y hx hxy
    have hBsub : closedBall x δ ⊆ cthickening δ₀ S := by
      refine (closedBall_subset_cthickening (hts hx) δ).trans ?_
      refine (cthickening_cthickening_subset hδ.le hδ.le S).trans ?_
      rw [show δ + δ = δ₀ by rw [hδdef]; ring]
    have hxB : x ∈ closedBall x δ := mem_closedBall_self hδ.le
    have hyB : y ∈ closedBall x δ := by rw [mem_closedBall, dist_comm]; exact hxy.le
    have hxO : x ∈ O := hsub (hBsub hxB)
    have hyO : y ∈ O := hsub (hBsub hyB)
    rw [hFd' x hxO, hFd' y hyO]
    refine section5_cutoff_deriv_local (O := O) (B := closedBall x δ) hχ hχ1
      (fun z hz => (hfc z hz).differentiableAt (by norm_num)) (fun z hz => hsub (hBsub hz))
      (convex_closedBall _ _) hxB hyB K Lχ Lχ' Mχ' M₂ ?_ ?_ ?_ (hMχ' y) (fun z hz => (hM₂ z (hBsub hz)).1)
      (fun z hz => (hM₂ z (hBsub hz)).2) (hM₂ y (hBsub hyB)).2
    · rw [← dist_eq_norm, ← dist_eq_norm]; exact hK.dist_le_mul x hxO y hyO
    · rw [← dist_eq_norm, ← dist_eq_norm]; exact hLχ.dist_le_mul x y
    · rw [← dist_eq_norm, ← dist_eq_norm]; exact hLχ'.dist_le_mul x y
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0)
  refine ⟨Real.toNNReal (max L₁ (2 * M₃ / δ)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hL : max L₁ (2 * M₃ / δ) ≤ ((Real.toNNReal (max L₁ (2 * M₃ / δ)) : ℝ≥0) : ℝ) := Real.le_coe_toNNReal _
  have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
  by_cases hd : dist x y < δ
  · by_cases hxt : x ∈ tsupport χ
    · exact (key x y hxt hd).trans (by nlinarith [le_max_left L₁ (2 * M₃ / δ), hL, hn])
    · by_cases hyt : y ∈ tsupport χ
      · rw [norm_sub_rev, norm_sub_rev x y]
        exact (key y x hyt (by rwa [dist_comm])).trans (by nlinarith [le_max_left L₁ (2 * M₃ / δ), hL, hn, norm_nonneg (y - x)])
      · rw [hFd x hxt, hFd y hyt]; simp only [sub_self, norm_zero]
        exact mul_nonneg (NNReal.coe_nonneg _) hn
  · rw [not_lt] at hd
    rw [dist_eq_norm] at hd
    have h2 : ‖fderiv ℝ (fun x => χ x * f x) x - fderiv ℝ (fun x => χ x * f x) y‖ ≤ 2 * M₃ :=
      (norm_sub_le _ _).trans (by linarith [hM₃ x, hM₃ y])
    have h3 : 2 * M₃ ≤ (2 * M₃ / δ) * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
    refine h2.trans (h3.trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) hn



end PaperFormalization.Internal

end
