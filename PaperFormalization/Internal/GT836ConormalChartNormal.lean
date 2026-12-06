module

public import PaperFormalization.Internal.GT836ConormalChartMap
public import PaperFormalization.Internal.GT836ConormalChartSide
public import PaperFormalization.Internal.GT836ConormalChartBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # V02 conormal chart: normal-constant data, the boundary skew lower bound and the constants -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_fderiv_normal_eq_zero {n : ℕ} (j : Fin n)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hP : ∀ x ∈ U, b (gt836_normalProjection n j x) = b x) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hd : DifferentiableAt ℝ b x) :
    fderiv ℝ b x (PiLp.single 2 j (1 : ℝ)) = 0 := by
  set e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ) with he
  have hγ : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have h1 : HasDerivAt (fun t : ℝ => b (x + t • e)) (fderiv ℝ b x e) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hPe : gt836_normalProjection n j e = 0 := by
    ext i
    rw [gt836_normalProjection_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [he, hij]
  have hev : (fun t : ℝ => b (x + t • e)) =ᶠ[nhds 0] fun _ => b x := by
    have hmem : ∀ᶠ t in nhds (0 : ℝ), x + t • e ∈ U :=
      hγ.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [hmem] with t ht
    rw [← hP _ ht, map_add, map_smul, hPe, smul_zero, add_zero, hP x hx]
  have h2 : HasDerivAt (fun t : ℝ => b (x + t • e)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (b x)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem gt836_chart_projection_single {n : ℕ} (j : Fin n) :
    gt836_normalProjection n j (PiLp.single 2 j (1 : ℝ)) = 0 := by
  ext i
  rw [gt836_normalProjection_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

theorem gt836_chart_skew_lower {n : ℕ} (j : Fin n)
    (Db : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (g : EuclideanSpace ℝ (Fin n))
    (hg : ∀ v, inner ℝ g v = Db v)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ v, M v = v + Db v • PiLp.single 2 j (1 : ℝ) - v j • g)
    (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ≤ ‖M v‖ := by
  have h1 : inner ℝ (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) v = v j := by
    simp [EuclideanSpace.inner_single_left]
  have hin : inner ℝ (M v) v = ‖v‖ ^ 2 := by
    rw [hM]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h1, hg,
      real_inner_self_eq_norm_sq]
    ring
  have h2 := real_inner_le_norm (M v) v
  rw [hin] at h2
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) hpos

theorem gt836_chart_constants {β : ℝ≥0} (hβ : 0 < β) {r M L₀ H : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hL₀ : 1 ≤ L₀) (hH : 0 ≤ H) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ L₀ * s ≤ r / 2 ∧ H * s ^ (β : ℝ) ≤ 1 / 2 ∧
      (H + M * H + M * L₀ ^ 2) * (2 * s) ^ (β : ℝ) ≤ 1 / 2 := by
  have hMH := mul_nonneg hM hH
  have hML := mul_nonneg hM (sq_nonneg L₀)
  set Q := 1 + H + M * H + M * L₀ ^ 2 with hQdef
  have hQ : 0 < Q := by linarith
  set δ := 1 / (2 * Q) with hδdef
  have hδ : 0 < δ := div_pos one_pos (mul_pos two_pos hQ)
  have hβ0 : (β : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hβ)
  have hL0 : 0 < L₀ := by linarith
  set t := δ ^ ((β : ℝ)⁻¹) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hδ _
  set s := min (r / (2 * L₀)) (t / 2) with hsdef
  have hr2 : 0 < r / (2 * L₀) := div_pos hr (mul_pos two_pos hL0)
  have hs0 : 0 < s := lt_min hr2 (half_pos ht0)
  have hsr2 : s ≤ r / (2 * L₀) := min_le_left _ _
  have hst : s ≤ t / 2 := min_le_right _ _
  have h2s : (2 * s) ^ (β : ℝ) ≤ δ := by
    calc (2 * s) ^ (β : ℝ) ≤ t ^ (β : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) β.coe_nonneg
      _ = δ := Real.rpow_inv_rpow hδ.le hβ0
  have hs2s : s ^ (β : ℝ) ≤ (2 * s) ^ (β : ℝ) :=
    Real.rpow_le_rpow hs0.le (by linarith) β.coe_nonneg
  have hQne : Q ≠ 0 := hQ.ne'
  have hL0ne : L₀ ≠ 0 := hL0.ne'
  have hQδ : Q * δ = 1 / 2 := by
    rw [hδdef]
    field_simp
  refine ⟨s, hs0, ?_, ?_, ?_, ?_⟩
  · have h1 : r / (2 * L₀) < r := by
      rw [div_lt_iff₀ (mul_pos two_pos hL0)]
      nlinarith
    linarith
  · calc L₀ * s ≤ L₀ * (r / (2 * L₀)) := mul_le_mul_of_nonneg_left hsr2 hL0.le
      _ = r / 2 := by field_simp
  · calc H * s ^ (β : ℝ) ≤ H * δ := mul_le_mul_of_nonneg_left (hs2s.trans h2s) hH
      _ ≤ Q * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = 1 / 2 := hQδ
  · calc (H + M * H + M * L₀ ^ 2) * (2 * s) ^ (β : ℝ) ≤ (H + M * H + M * L₀ ^ 2) * δ :=
          mul_le_mul_of_nonneg_left h2s (by linarith)
      _ ≤ Q * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = 1 / 2 := hQδ

end PaperFormalization.Internal

end
