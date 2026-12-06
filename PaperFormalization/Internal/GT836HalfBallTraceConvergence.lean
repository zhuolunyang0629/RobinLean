module

public import PaperFormalization.Internal.GT836HalfBallTraceDilation

/-! # V09b: diagonal convergence of the approximants

Along `t_k → 0+`, the approximants of the contracted functions converge to the original function and
gradient in `L²` of the half ball. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- Real triangle inequality for `L²` seminorms. -/
theorem toReal_eLpNorm_sub_le {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {f g h : α → G} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (eLpNorm (f - h) 2 μ).toReal ≤ (eLpNorm (f - g) 2 μ).toReal + (eLpNorm (g - h) 2 μ).toReal := by
  have := dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)
  rwa [dist_toLp_eq, dist_toLp_eq, dist_toLp_eq] at this

/-- Scalar convergence of the diagonal approximants. -/
theorem tendsto_scalar_of_dil {n : ℕ} {W : O n} {F : E n → ℝ} (hFm : MemLp F 2 volume) (e : E n)
    {t : ℕ → ℝ} (ht0 : ∀ k, 0 < t k) (ht2 : ∀ k, t k ≤ 1 / 2) (htlim : Tendsto t atTop (𝓝[>] 0))
    {v : ℕ → E n → ℝ} (hvm : ∀ k, MemLp (v k) 2 volume)
    (hvf : ∀ k, (eLpNorm (fun x => v k x - F (dil e (t k) x)) 2
      (volume.restrict (W : Set (E n)))).toReal < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k => (eLpNorm (fun x => v k x - F x) 2
      (volume.restrict (W : Set (E n)))).toReal) atTop (𝓝 0) := by
  have hD := (tendsto_dil_sub e hFm).comp htlim
  have hbound (k : ℕ) : (eLpNorm (fun x => v k x - F x) 2 (volume.restrict (W : Set (E n)))).toReal ≤
      1 / ((k : ℝ) + 1) + (eLpNorm (fun x => F (dil e (t k) x) - F x) 2 volume).toReal := by
    have hcomp : MemLp (fun x => F (dil e (t k) x)) 2 volume :=
      memLp_two_comp_of_map_le (continuous_dil e (t k)).aemeasurable
        (map_dil_le e (ht0 k).le (ht2 k)) hFm
    have h1 : (eLpNorm (fun x => v k x - F x) 2 (volume.restrict (W : Set (E n)))).toReal ≤
        (eLpNorm (fun x => v k x - F (dil e (t k) x)) 2 (volume.restrict (W : Set (E n)))).toReal +
        (eLpNorm (fun x => F (dil e (t k) x) - F x) 2 (volume.restrict (W : Set (E n)))).toReal :=
      toReal_eLpNorm_sub_le ((hvm k).restrict _) (hcomp.restrict _) (hFm.restrict _)
    have h2 : (eLpNorm (fun x => F (dil e (t k) x) - F x) 2 (volume.restrict (W : Set (E n)))).toReal
        ≤ (eLpNorm (fun x => F (dil e (t k) x) - F x) 2 volume).toReal :=
      ENNReal.toReal_mono (hcomp.sub hFm).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact h1.trans (add_le_add (hvf k).le h2)
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound ?_
  have := tendsto_one_div_add_atTop_nhds_zero_nat.add hD
  rw [add_zero] at this
  exact this

/-- One-step gradient bound for the contracted approximants. -/
theorem gradient_bound_of_dil {n : ℕ} {W : O n} {H : E n → E n} (hHm : MemLp H 2 volume)
    (e : E n) {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) {G : E n → E n} (hGm : MemLp G 2 volume) :
    (eLpNorm (fun x => G x - H x) 2 (volume.restrict (W : Set (E n)))).toReal ≤
      (eLpNorm (fun x => G x - (1 - t) • H (dil e t x)) 2
          (volume.restrict (W : Set (E n)))).toReal +
        t * (((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal *
          (eLpNorm H 2 volume).toReal) +
        (eLpNorm (fun x => H (dil e t x) - H x) 2 volume).toReal := by
  have hmapk := map_dil_le e ht0.le ht2
  have hcomp : MemLp (fun x => H (dil e t x)) 2 volume :=
    memLp_two_comp_of_map_le (continuous_dil e t).aemeasurable hmapk hHm
  have hcomp' : MemLp (fun x => (1 - t) • H (dil e t x)) 2 volume := hcomp.const_smul (1 - t)
  have h1 : (eLpNorm (fun x => G x - H x) 2 (volume.restrict (W : Set (E n)))).toReal ≤
      (eLpNorm (fun x => G x - (1 - t) • H (dil e t x)) 2
        (volume.restrict (W : Set (E n)))).toReal +
      (eLpNorm (fun x => (1 - t) • H (dil e t x) - H x) 2
        (volume.restrict (W : Set (E n)))).toReal :=
    toReal_eLpNorm_sub_le (hGm.restrict _) (hcomp'.restrict _) (hHm.restrict _)
  have h2 : (eLpNorm (fun x => (1 - t) • H (dil e t x) - H x) 2
        (volume.restrict (W : Set (E n)))).toReal ≤
      (eLpNorm (fun x => (1 - t) • H (dil e t x) - H (dil e t x)) 2
        (volume.restrict (W : Set (E n)))).toReal +
      (eLpNorm (fun x => H (dil e t x) - H x) 2 (volume.restrict (W : Set (E n)))).toReal :=
    toReal_eLpNorm_sub_le (hcomp'.restrict _) (hcomp.restrict _) (hHm.restrict _)
  have h3 : (eLpNorm (fun x => H (dil e t x) - H x) 2 (volume.restrict (W : Set (E n)))).toReal
      ≤ (eLpNorm (fun x => H (dil e t x) - H x) 2 volume).toReal :=
    ENNReal.toReal_mono (hcomp.sub hHm).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hpt : ∀ᵐ x ∂(volume.restrict (W : Set (E n))),
      ‖(1 - t) • H (dil e t x) - H (dil e t x)‖ ≤ t * ‖H (dil e t x)‖ :=
    ae_of_all _ fun x => by
      have : (1 - t) • H (dil e t x) - H (dil e t x) = -(t • H (dil e t x)) := by
        rw [sub_smul, one_smul]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have h4 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hcomp'.sub hcomp).restrict (W : Set (E n))).aestronglyMeasurable hpt 2
  have h5 : (eLpNorm (fun x => (1 - t) • H (dil e t x) - H (dil e t x)) 2
        (volume.restrict (W : Set (E n)))).toReal ≤
      t * (eLpNorm (fun x => H (dil e t x)) 2 (volume.restrict (W : Set (E n)))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hcomp.restrict _).eLpNorm_ne_top) h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le] at this
  have h6 : (eLpNorm (fun x => H (dil e t x)) 2 (volume.restrict (W : Set (E n)))).toReal ≤
      (eLpNorm (fun x => H (dil e t x)) 2 volume).toReal :=
    ENNReal.toReal_mono hcomp.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h7 : (eLpNorm (fun x => H (dil e t x)) 2 volume).toReal ≤
      ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal *
        (eLpNorm H 2 volume).toReal :=
    lpNorm_two_comp_le_of_map_le (continuous_dil e t).aemeasurable hmapk hHm
  have h8 := mul_le_mul_of_nonneg_left (h6.trans h7) ht0.le
  linarith

/-- Gradient convergence of the diagonal approximants. -/
theorem tendsto_gradient_of_dil {n : ℕ} {W : O n} {H : E n → E n} (hHm : MemLp H 2 volume)
    (e : E n) {t : ℕ → ℝ} (ht0 : ∀ k, 0 < t k) (ht2 : ∀ k, t k ≤ 1 / 2)
    (htlim : Tendsto t atTop (𝓝[>] 0))
    {G : ℕ → E n → E n} (hGm : ∀ k, MemLp (G k) 2 volume)
    (hvg : ∀ k, (eLpNorm (fun x => G k x - (1 - t k) • H (dil e (t k) x)) 2
      (volume.restrict (W : Set (E n)))).toReal < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k => (eLpNorm (fun x => G k x - H x) 2
      (volume.restrict (W : Set (E n)))).toReal) atTop (𝓝 0) := by
  have hDH := (tendsto_dil_sub e hHm).comp htlim
  set M₀ : ℝ := ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal *
    (eLpNorm H 2 volume).toReal with hM₀
  have hbound (k : ℕ) : (eLpNorm (fun x => G k x - H x) 2 (volume.restrict (W : Set (E n)))).toReal ≤
      1 / ((k : ℝ) + 1) + t k * M₀ +
        (eLpNorm (fun x => H (dil e (t k) x) - H x) 2 volume).toReal := by
    have := gradient_bound_of_dil (W := W) hHm e (ht0 k) (ht2 k) (hGm k)
    rw [← hM₀] at this
    linarith [hvg k]
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound ?_
  have htl : Tendsto t atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp htlim |>.1
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.add (htl.mul_const M₀)).add hDH
  rw [zero_mul, add_zero, add_zero] at this
  exact this

end PaperFormalization.Internal.GT836TraceChart

end
