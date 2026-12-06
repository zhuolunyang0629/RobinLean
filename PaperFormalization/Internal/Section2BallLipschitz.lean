module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperFormalization.Internal.GapDomainFrame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Balls have Lipschitz boundaries (GT 8.36 route)

At a boundary point of `B(c, ρ)` an orthonormal frame whose vertical axis is the inward
normal exhibits the ball locally as the strict epigraph of the lower spherical cap
`y ↦ ρ - √(ρ² - ‖y‖²)`, which is `1`-Lipschitz on `B(0, ρ/2)`.
-/

set_option autoImplicit false

public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- A coordinate isometry `ℝᵈ ≃ ℝᵈ⁻¹ × ℝ` exists in every positive dimension. -/
theorem section2_ball_coordinates_exist {d : ℕ} (hd : 1 ≤ d) :
    Nonempty (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) := by
  have hdim : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) = d := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)).finrank_eq]
    simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
      Module.finrank_self]
    omega
  exact ⟨((stdOrthonormalBasis ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ))).reindex
    (finCongr hdim)).repr.symm⟩

/-- The lower spherical cap `y ↦ ρ - √(ρ² - ‖y‖²)` is `1`-Lipschitz on `B(0, ρ/2)`. -/
theorem section2_ball_cap_lipschitz {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzOnWith 1 (fun y : EuclideanSpace ℝ (Fin m) => ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
      (Metric.ball 0 (ρ / 2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hy' : ‖y‖ < ρ / 2 := by simpa using hy
  have hz' : ‖z‖ < ρ / 2 := by simpa using hz
  have ha : ρ ^ 2 / 4 ≤ ρ ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hb : ρ ^ 2 / 4 ≤ ρ ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq (s : ℝ) (hs : ρ ^ 2 / 4 ≤ s) : ρ / 2 ≤ Real.sqrt s := by
    rw [show ρ / 2 = Real.sqrt ((ρ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsa := hsq _ ha
  have hsb := hsq _ hb
  have hprod : (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) *
      (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) + Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) = ‖y‖ ^ 2 - ‖z‖ ^ 2 := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ ρ ^ 2 - ‖z‖ ^ 2 by nlinarith)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ ρ ^ 2 - ‖y‖ ^ 2 by nlinarith)
    nlinarith [h1, h2]
  have hab := gap_norm_sq_diff_bound y z (ρ / 2) hy'.le hz'.le
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have hrw : ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) - (ρ - Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2)) =
      Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) := by ring
  rw [hrw]
  set D := Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)
  have hS : ρ ≤ Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) + Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) := by linarith
  have habs : |D| * (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) + Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) =
      |‖y‖ ^ 2 - ‖z‖ ^ 2| := by
    rw [← hprod, abs_mul, abs_of_pos (by linarith : (0 : ℝ) <
      Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) + Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))]
  have hle : |D| * ρ ≤ ρ * ‖y - z‖ := by
    calc |D| * ρ ≤ |D| * (Real.sqrt (ρ ^ 2 - ‖z‖ ^ 2) + Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hS (abs_nonneg _)
      _ = |‖y‖ ^ 2 - ‖z‖ ^ 2| := habs
      _ ≤ 2 * (ρ / 2) * ‖y - z‖ := hab
      _ = ρ * ‖y - z‖ := by ring
  nlinarith [abs_nonneg D, norm_nonneg (y - z)]

/-- Every Euclidean ball has a local Lipschitz graph boundary. -/
theorem section2_ball_has_lipschitz_boundary {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Geometry.has_lipschitz_boundary
      (⟨Metric.ball c ρ, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  change x ∈ frontier (Metric.ball c ρ) at hx
  have hdist : dist x c = ρ := Metric.frontier_ball_subset_sphere hx
  have hρ : 0 < ρ := by
    by_contra h
    rw [Metric.ball_eq_empty.mpr (not_lt.mp h), frontier_empty] at hx
    exact hx
  have hxc : x ≠ c := by
    intro h
    rw [h, dist_self] at hdist
    linarith
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exact absurd (Subsingleton.elim x c) hxc
    · exact h
  obtain ⟨Q₀⟩ := section2_ball_coordinates_exist hd
  let e : EuclideanSpace ℝ (Fin d) := ρ⁻¹ • (c - x)
  have he : ‖e‖ = 1 := by
    have h1 : ‖c - x‖ = ρ := by rw [← dist_eq_norm, dist_comm, hdist]
    simp only [e, norm_smul, h1, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    exact inv_mul_cancel₀ hρ.ne'
  have hv : ‖Q₀ e‖ = 1 := by rw [Q₀.norm_map, he]
  obtain ⟨J, hJ⟩ := gap_axis_frame (Q₀ e) hv
  let Q := Q₀.trans J.symm
  have hQe : Q (x - c) = WithLp.toLp 2 (0, -ρ) := by
    have hxc' : x - c = (-ρ) • e := by
      simp only [e, smul_smul, neg_mul, mul_inv_cancel₀ hρ.ne', neg_smul, one_smul, neg_sub]
    have h1 : J.symm (Q₀ e) = WithLp.toLp 2 (0, 1) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hJ 1, one_smul]
    rw [hxc', map_smul]
    change (-ρ) • J.symm (Q₀ e) = _
    rw [h1]
    apply WithLp.ofLp_injective 2
    ext <;> simp
  refine ⟨ρ / 2, by positivity, Q, fun y => ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2), by simp [Real.sqrt_sq hρ.le], 1,
    section2_ball_cap_lipschitz hρ, ?_⟩
  intro y t hy ht
  change x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Metric.ball c ρ ↔ _
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖x + Q.symm (WithLp.toLp 2 (y, t)) - c‖ ^ 2 = ‖y‖ ^ 2 + (t - ρ) ^ 2 := by
    have h1 : x + Q.symm (WithLp.toLp 2 (y, t)) - c =
        Q.symm (WithLp.toLp 2 (y, t) + WithLp.toLp 2 (0, -ρ)) := by
      rw [map_add, ← hQe, LinearIsometryEquiv.symm_apply_apply]
      abel
    rw [h1, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, add_zero,
      Real.norm_eq_abs, sq_abs]
    ring
  have hst : 0 ≤ ρ - t := by
    have := (abs_lt.mp ht).2
    linarith
  rw [← sq_lt_sq₀ (norm_nonneg _) hρ.le, hnorm]
  constructor
  · intro h
    have h2 : (ρ - t) ^ 2 < ρ ^ 2 - ‖y‖ ^ 2 := by nlinarith
    have := (Real.lt_sqrt hst).mpr h2
    linarith
  · intro h
    have h2 : ρ - t < Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) := by linarith
    have := (Real.lt_sqrt hst).mp h2
    nlinarith

end PaperFormalization.Internal

end
