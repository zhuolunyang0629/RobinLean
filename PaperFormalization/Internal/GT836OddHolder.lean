module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- Odd Hölder extension across `{x_j = 0}` (GT 8.36 route): the odd reflection `fe`
of a function `f` vanishing on the plane, Hölder on the half ball, is Hölder on the full ball
with norm at most twice the half-ball norm. -/
theorem gt836_odd_holder_extension :
    ∀ (n : ℕ) (j : Fin n) (r : ℝ), 0 < r →
    ∀ (β : ℝ≥0), 0 < β → β < 1 →
    let E := EuclideanSpace ℝ (Fin n)
    let S : Set E := {x ∈ Metric.closedBall (0 : E) r | 0 ≤ x j}
    let R : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then -x i else x i)
    ∀ f : E → ℝ,
    (∀ x ∈ Metric.closedBall (0 : E) r, x j = 0 → f x = 0) →
    eHolderNorm β (fun x : S => f x) < ⊤ →
    let fe := fun x : E => if 0 ≤ x j then f x else -f (R x)
    eHolderNorm β (fun x : Metric.closedBall (0 : E) r => fe x) ≤
      2 * eHolderNorm β (fun x : S => f x) := by
  intro n j r hr β hβ hβ1
  dsimp only
  intro f hzero hfinite
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r | 0 ≤ x j}
  let R : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) := fun x => WithLp.toLp 2 (fun i => if i = j then -x i else x i)
  let fe : (EuclideanSpace ℝ (Fin n)) → ℝ := fun x => if 0 ≤ x j then f x else -f (R x)
  let K : ℝ≥0 := nnHolderNorm β (fun x : S => f x)
  have hmem : MemHolder β (fun x : S => f x) := eHolderNorm_lt_top.mp hfinite
  have hH : HolderWith K β (fun x : S => f x) := by
    dsimp [K]
    exact hmem.holderWith
  have hKle' : K ≤ 2 * K := by
    rw [two_mul]
    exact le_add_self
  have hKle : (K : ℝ≥0∞) ≤ ((2 * K : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hKle'
  have hKmul (d : ℝ≥0∞) : (K : ℝ≥0∞) * d ≤ ((2 * K : ℝ≥0) : ℝ≥0∞) * d :=
    mul_le_mul_left hKle d
  have hRnorm (x : (EuclideanSpace ℝ (Fin n))) : ‖R x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hij : i = j
    · subst i
      simp [R]
    · simp [R, hij]
  have hRsub (x y : (EuclideanSpace ℝ (Fin n))) : R x - R y = R (x - y) := by
    ext i
    by_cases hij : i = j <;> simp [R, hij] <;> ring
  have hRdist (x y : (EuclideanSpace ℝ (Fin n))) : edist (R x) (R y) = edist x y := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hRsub, hRnorm]
  have hRfix (x : (EuclideanSpace ℝ (Fin n))) (hx : x j = 0) : R x = x := by
    ext i
    by_cases hij : i = j <;> simp [R, hij, hx]
  have hRcoord (x : (EuclideanSpace ℝ (Fin n))) : (R x) j = -x j := by simp [R]
  have hRball (x : (EuclideanSpace ℝ (Fin n))) (hx : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r) :
      R x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r := by
    apply Metric.mem_closedBall.mpr
    have hd : dist (R x) 0 = dist x 0 := by
      rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, hRnorm]
    rw [hd]
    exact Metric.mem_closedBall.mp hx
  have hpoint (x y : (EuclideanSpace ℝ (Fin n)))
      (hxball : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r)
      (hyball : y ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r)
      (hxj : 0 ≤ x j) (hyj : 0 ≤ y j) :
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
    have h := hH (⟨x, hxball, hxj⟩ : S) (⟨y, hyball, hyj⟩ : S)
    simpa using h
  have hnegReal (a b : ℝ) : edist (-a) (-b) = edist a b := by
    simp [edist_dist, Real.dist_eq]
  have hnegZero (a : ℝ) : edist (0 : ℝ) (-a) = edist 0 a := by
    simpa using hnegReal 0 a
  have hzeroOn (x : (EuclideanSpace ℝ (Fin n))) (hxball : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r)
      (hxj : x j = 0) : f x = 0 := hzero x hxball hxj
  have hcross (x y : (EuclideanSpace ℝ (Fin n)))
      (hxball : x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r)
      (hyball : y ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r)
      (hxj : 0 ≤ x j) (hyj : y j < 0) :
      edist (f x) (-f (R y)) ≤
        ((2 * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
    have hden : 0 < x j - y j := by linarith
    let t : ℝ := x j / (x j - y j)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      exact div_nonneg hxj hden.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hden]
      linarith
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    let z : (EuclideanSpace ℝ (Fin n)) := AffineMap.lineMap x y t
    have hzball : z ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r :=
      (convex_closedBall (0 : (EuclideanSpace ℝ (Fin n))) r).lineMap_mem hxball hyball ht
    have hzj : z j = 0 := by
      dsimp [z]
      rw [AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [t]
      field_simp [ne_of_gt hden]
      ring
    have hzseg : z ∈ segment ℝ x y := lineMap_mem_segment ℝ x y ht
    have hz0 : f z = 0 := hzeroOn z hzball hzj
    have hdistxz : edist x z ≤ edist x y := by
      rw [edist_dist, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [dist_eq_norm, dist_eq_norm]
      simpa only [norm_sub_rev] using norm_sub_le_of_mem_segment hzseg
    have hzseg' : z ∈ segment ℝ y x := by
      simpa only [segment_symm] using hzseg
    have hdistzy : edist z y ≤ edist x y := by
      rw [edist_dist, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sub_le_of_mem_segment hzseg'
    have hdistzRy : edist z (R y) ≤ edist x y := by
      rw [← hRfix z hzj, hRdist]
      exact hdistzy
    have hfxz : edist (f x) (f z) ≤
        (K : ℝ≥0∞) * edist x z ^ (β : ℝ) :=
      hpoint x z hxball hzball hxj (by rw [hzj])
    have hfzRy : edist (f z) (f (R y)) ≤
        (K : ℝ≥0∞) * edist z (R y) ^ (β : ℝ) :=
      hpoint z (R y) hzball (hRball y hyball) (by rw [hzj])
        (by rw [hRcoord]; linarith)
    have hpowxz : edist x z ^ (β : ℝ) ≤ edist x y ^ (β : ℝ) :=
      ENNReal.rpow_le_rpow hdistxz β.coe_nonneg
    have hpowzRy : edist z (R y) ^ (β : ℝ) ≤ edist x y ^ (β : ℝ) :=
      ENNReal.rpow_le_rpow hdistzRy β.coe_nonneg
    calc
      edist (f x) (-f (R y)) ≤ edist (f x) (f z) + edist (f z) (-f (R y)) :=
        edist_triangle _ _ _
      _ = edist (f x) (f z) + edist (f z) (f (R y)) := by rw [hz0, hnegZero]
      _ ≤ (K : ℝ≥0∞) * edist x z ^ (β : ℝ) +
          (K : ℝ≥0∞) * edist z (R y) ^ (β : ℝ) := add_le_add hfxz hfzRy
      _ ≤ (K : ℝ≥0∞) * edist x y ^ (β : ℝ) +
          (K : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
        exact add_le_add
          (mul_le_mul_right hpowxz (K : ℝ≥0∞))
          (mul_le_mul_right hpowzRy (K : ℝ≥0∞))
      _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
        simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring
  have hOn : HolderOnWith (2 * K) β fe (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r) := by
    intro x hx y hy
    by_cases hxj : 0 ≤ x j
    · by_cases hyj : 0 ≤ y j
      · simp only [fe, if_pos hxj, if_pos hyj]
        exact (hpoint x y hx hy hxj hyj).trans (hKmul _)
      · have hyneg : y j < 0 := lt_of_not_ge hyj
        simp only [fe, if_pos hxj, if_neg hyj]
        exact hcross x y hx hy hxj hyneg
    · have hxneg : x j < 0 := lt_of_not_ge hxj
      by_cases hyj : 0 ≤ y j
      · have hc := hcross y x hy hx hyj hxneg
        calc
          edist (fe x) (fe y) = edist (f y) (-f (R x)) := by
            simp only [fe, if_neg hxj, if_pos hyj]
            exact edist_comm _ _
          _ ≤ ((2 * K : ℝ≥0) : ℝ≥0∞) * edist y x ^ (β : ℝ) := hc
          _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by rw [edist_comm]
      · have hyneg : y j < 0 := lt_of_not_ge hyj
        have hRxj : 0 ≤ (R x) j := by rw [hRcoord]; linarith
        have hRyj : 0 ≤ (R y) j := by rw [hRcoord]; linarith
        have hval := hpoint (R x) (R y) (hRball x hx) (hRball y hy) hRxj hRyj
        calc
          edist (fe x) (fe y) = edist (f (R x)) (f (R y)) := by
            simp only [fe, if_neg hxj, if_neg hyj, hnegReal]
          _ ≤ (K : ℝ≥0∞) * edist (R x) (R y) ^ (β : ℝ) := hval
          _ ≤ ((2 * K : ℝ≥0) : ℝ≥0∞) * edist (R x) (R y) ^ (β : ℝ) :=
            hKmul _
          _ = ((2 * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by rw [hRdist]
  have hfull : HolderWith (2 * K) β
      (fun x : Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r => fe x) := by
    intro x y
    exact hOn x x.property y y.property
  calc
    eHolderNorm β (fun x : Metric.closedBall (0 : (EuclideanSpace ℝ (Fin n))) r => fe x) ≤
        ((2 * K : ℝ≥0) : ℝ≥0∞) := hfull.eHolderNorm_le
    _ = 2 * (K : ℝ≥0∞) := by simp [ENNReal.coe_mul]
    _ ≤ 2 * eHolderNorm β (fun x : S => f x) := by
      exact mul_le_mul_right coe_nnHolderNorm_le_eHolderNorm 2

end PaperFormalization.Internal
