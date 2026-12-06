module

public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import PaperFormalization.Internal.Section5AffineBridgeStep
import PaperFormalization.Internal.Section5AffineBridgeWall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# The lateral wall cutoff of a gap chart

A smooth cutoff in the horizontal chart coordinate, equal to one away from the lateral wall,
with a `k`-uniform bound on `(R² − |t|²)|∇χ_k|`; smooth functions vanishing on the wall decay
linearly towards it.
-/

set_option autoImplicit false

@[expose] public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff

namespace PaperFormalization.Internal

/-- The lateral wall cutoff of the gap chart: equal to one where `(k+1)(R² − |t|²) ≥ 2` and to
zero where `(k+1)(R² − |t|²) ≤ 1`, with `t = (Q (x - a)).fst`. -/
noncomputable def section5UHWallCutoff {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (((k : ℝ) + 1) * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) - 1)

section Cutoff

variable {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
  (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))

theorem section5UH_chart_fst_contDiff :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).contDiff.comp
    (Q.contDiff.comp (contDiff_id.sub contDiff_const))

theorem section5UH_chart_fst_continuous :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) :=
  (section5UH_chart_fst_contDiff a Q).continuous

theorem section5UHWallCutoff_contDiff (R : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (section5UHWallCutoff a Q R k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (section5UH_chart_fst_contDiff a Q)))).sub contDiff_const)

theorem section5UHWallCutoff_mem_Icc (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    section5UHWallCutoff a Q R k x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem section5UHWallCutoff_tsupport {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∀ x ∈ tsupport (section5UHWallCutoff a Q R k), ‖(Q (x - a)).fst‖ < R := by
  have hκ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : tsupport (section5UHWallCutoff a Q R k) ⊆
      {x | ‖(Q (x - a)).fst‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1)} := by
    apply closure_minimal
    · intro x hx
      have hne : Real.smoothTransition (((k : ℝ) + 1) * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) - 1) ≠ 0 :=
        hx
      have hpos : 0 < ((k : ℝ) + 1) * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) - 1 := by
        by_contra h
        exact hne (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
      show ‖(Q (x - a)).fst‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1)
      have h2 : 1 / ((k : ℝ) + 1) ≤ R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2 := by
        rw [div_le_iff₀ hκ]; linarith
      linarith
    · exact isClosed_le ((continuous_norm.comp (section5UH_chart_fst_continuous a Q)).pow 2)
        continuous_const
  intro x hx
  have h1 : ‖(Q (x - a)).fst‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1) := hsub hx
  have h2 : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hκ
  nlinarith [norm_nonneg (Q (x - a)).fst]

theorem section5UHWallCutoff_eventually {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖(Q (x - a)).fst‖ < R) :
    ∀ᶠ k : ℕ in atTop, section5UHWallCutoff a Q R k x = 1 ∧
      fderiv ℝ (section5UHWallCutoff a Q R k) x = 0 := by
  have hc : 0 < R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2 := by nlinarith [norm_nonneg (Q (x - a)).fst]
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
      ((k : ℝ) + 1) * (R ^ 2 - ‖(Q (y - a)).fst‖ ^ 2) - 1) :=
    (continuous_const.mul (continuous_const.sub
      ((continuous_norm.comp (section5UH_chart_fst_continuous a Q)).pow 2))).sub continuous_const
  have hx1 : 1 < ((k : ℝ) + 1) * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) - 1 := by
    have h1 : (N : ℝ) ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : 3 ≤ ((k : ℝ) + 1) * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) := by
      have := (div_le_iff₀ hc).mp (hN.trans h1)
      linarith
    linarith
  have hev : section5UHWallCutoff a Q R k =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hx1)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

/-- The weighted cutoff gradient bound: `(R² − |t|²) |∇χ_k| ≤ 4 Cθ R`, uniformly in `k`. -/
theorem section5UHWallCutoff_fderiv_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), ‖(Q (x - a)).fst‖ < R →
      (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) * ‖fderiv ℝ (section5UHWallCutoff a Q R k) x‖ ≤ C := by
  obtain ⟨Cθ, hCθ0, hCθ⟩ := section5AffineBridge_step_deriv_bound
  refine ⟨4 * Cθ * R, by positivity, fun k x hx => ?_⟩
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap with hL
  have hLx : ∀ y, L y = (Q y).fst := fun y => rfl
  have hLn : ∀ y, ‖L y‖ ≤ ‖y‖ := fun y => by
    rw [hLx]
    exact (WithLp.norm_fst_le (x := Q y)).trans (le_of_eq (Q.norm_map y))
  set t := (Q (x - a)).fst with ht
  set κ : ℝ := (k : ℝ) + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun y => κ * (R ^ 2 - ‖(Q (y - a)).fst‖ ^ 2) - 1
    with hu
  have hpt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => L (y - a)) L x :=
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have hn2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n - 1)) => ‖z‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (L (x - a))) (L (x - a)) :=
    (hasStrictFDerivAt_norm_sq (L (x - a))).hasFDerivAt
  have hsq := hn2.comp x hpt
  have hu' : HasFDerivAt u (κ • (-(((2 : ℕ) • innerSL ℝ (L (x - a))).comp L))) x := by
    have := ((hsq.const_sub (R ^ 2)).const_mul κ).sub_const 1
    exact this
  have hχ : HasFDerivAt (section5UHWallCutoff a Q R k)
      (deriv Real.smoothTransition (u x) • (κ • (-(((2 : ℕ) • innerSL ℝ (L (x - a))).comp L)))) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt
      x hu'
  rw [hχ.fderiv]
  by_cases hd : deriv Real.smoothTransition (u x) = 0
  · rw [hd, zero_smul, norm_zero, mul_zero]; positivity
  · have hu01 : 0 ≤ u x ∧ u x ≤ 1 := by
      by_contra hc
      rw [not_and_or, not_le, not_le] at hc
      exact hd ((hCθ (u x)).2 hc)
    have hc : 0 ≤ R ^ 2 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
    have hk2 : κ * (R ^ 2 - ‖t‖ ^ 2) ≤ 2 := by
      have := hu01.2; simp only [hu] at this; rw [← ht] at this; linarith
    have hop : ‖deriv Real.smoothTransition (u x) • (κ • (-(((2 : ℕ) • innerSL ℝ (L (x - a))).comp L)))‖
        ≤ Cθ * (κ * (2 * ‖t‖)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, norm_mul, norm_neg,
        nsmul_eq_mul, Nat.cast_ofNat, Real.norm_eq_abs]
      have hin : |inner ℝ (L (x - a)) (L v)| ≤ ‖t‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hLn v) (norm_nonneg _))
      rw [abs_of_pos hκ0, abs_two]
      calc |deriv Real.smoothTransition (u x)| * (κ * (2 * |inner ℝ (L (x - a)) (L v)|))
          ≤ Cθ * (κ * (2 * (‖t‖ * ‖v‖))) := by
            gcongr
            exact (hCθ (u x)).1
        _ = Cθ * (κ * (2 * ‖t‖)) * ‖v‖ := by ring
    calc (R ^ 2 - ‖t‖ ^ 2) * ‖deriv Real.smoothTransition (u x) •
          (κ • (-(((2 : ℕ) • innerSL ℝ (L (x - a))).comp L)))‖
        ≤ (R ^ 2 - ‖t‖ ^ 2) * (Cθ * (κ * (2 * ‖t‖))) := mul_le_mul_of_nonneg_left hop hc
      _ = Cθ * (2 * ‖t‖) * (κ * (R ^ 2 - ‖t‖ ^ 2)) := by ring
      _ ≤ Cθ * (2 * R) * 2 := by
          have : Cθ * (2 * ‖t‖) ≤ Cθ * (2 * R) := by gcongr
          nlinarith [mul_nonneg hCθ0 (norm_nonneg t)]
      _ = 4 * Cθ * R := by ring

/-- A smooth function vanishing on the lateral wall decays linearly towards it, on bounded sets. -/
theorem section5UH_wall_decay {R : ℝ} (hR : 0 < R) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hwall : ∀ x, ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    ∃ C : ℝ, ∀ x ∈ S, ‖(Q (x - a)).fst‖ < R → |ψ x| ≤ C * (R ^ 2 - ‖(Q (x - a)).fst‖ ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hS
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ
  let P : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun q => ψ (a + Q.symm (e.symm q))
  have hP : ContDiff ℝ 1 P :=
    (hψ.of_le (by simp)).comp (contDiff_const.add (Q.symm.contDiff.comp e.symm.contDiff))
  have hPx : ∀ x : EuclideanSpace ℝ (Fin n), P ((Q (x - a)).fst, (Q (x - a)).snd) = ψ x := by
    intro x
    simp only [P]
    congr 1
    have : e.symm ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
    rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  have hPwall : ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = R → ∀ s, P (t, s) = 0 := by
    intro t ht s
    apply hwall
    have : Q (a + Q.symm (e.symm (t, s)) - a) = e.symm (t, s) := by
      rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
    rw [this]
    exact ht
  obtain ⟨C₂, hC₂⟩ := section5AffineBridge_wall_bound (M := M₀ + ‖a‖) hR hP hPwall
  refine ⟨C₂, fun x hx hxR => ?_⟩
  have hs : |(Q (x - a)).snd| ≤ M₀ + ‖a‖ := by
    have h1 := WithLp.norm_snd_le (x := Q (x - a))
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
    linarith [norm_sub_le x a, hM₀ x hx]
  have := hC₂ (Q (x - a)).fst (mem_ball_zero_iff.mpr hxR) (Q (x - a)).snd hs
  rwa [hPx] at this

end Cutoff

end PaperFormalization.Internal

end
