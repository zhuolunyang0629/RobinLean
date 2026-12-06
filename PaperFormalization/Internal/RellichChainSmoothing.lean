module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperFormalization.Internal.L2ConvolutionRepresentative
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-! # Uniform smooth approximants from approximate extension and mollification -/

set_option autoImplicit false

public section
open MeasureTheory PaperFormalization Filter
open scoped Topology ContDiff BigOperators NNReal
namespace PaperFormalization.Internal

private theorem rellichChain_memLp_smoothing {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : MemLp F 2 volume)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    MemLp (fun x ↦ ∫ y, b.normed volume y * F (x - y) ∂volume) 2 volume := by
  let u := hF.toLp F
  let A : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ∫ y, b.normed volume y • Lp.compMeasurePreserving (fun x ↦ x - y)
      (measurePreserving_sub_right volume y) u ∂volume
  have hrep := (integrable_smul_l2_translate_and_coeFn_integral_ae_eq u
    (b.continuous_normed (μ := volume)) (b.hasCompactSupport_normed (μ := volume))).2
  have heq (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, b.normed volume y • u (x - y) ∂volume) =
        ∫ y, b.normed volume y * F (x - y) ∂volume := by
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hF.coeFn_toLp] with y hy
    exact congrArg (fun z : ℝ ↦ b.normed volume y * z) hy
  exact (memLp_congr_ae (hrep.trans (Filter.Eventually.of_forall heq))).mp (Lp.memLp A)

/-- Uniform approximate extension, the mollification estimate and the smoothing bounds imply the uniform smooth-approximation proposition. -/
theorem rellich_r11_of_r07_r09_r10b
    (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hR07 :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ u : H,
        ∃ F : E → ℝ, ∃ G : E → E,
          MemLp F 2 volume ∧ MemLp G 2 volume ∧
          Sobolev.has_weak_gradient_on (⊤ : TopologicalSpace.Opens E) F G ∧
          (eLpNorm F 2 volume).toReal + (eLpNorm G 2 volume).toReal ≤ C * ‖u‖ ∧
          (eLpNorm (fun z ↦ F z - u.val.fst z) 2 μ).toReal ≤ ε * ‖u‖)
    (hR09 : let E := EuclideanSpace ℝ (Fin d)
      ∀ (f : E → ℝ) (g : E → E), MemLp f 2 volume → MemLp g 2 volume →
      Sobolev.has_weak_gradient_on (⊤ : TopologicalSpace.Opens E) f g →
      ∀ b : ContDiffBump (0 : E),
        (eLpNorm (fun x ↦ (∫ y, b.normed volume y * f (x - y) ∂volume) - f x)
          2 volume).toReal ≤ b.rOut * (eLpNorm g 2 volume).toReal)
    (hR10b : let E := EuclideanSpace ℝ (Fin d)
      ∀ ρ : E → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∃ C : ℝ≥0, ∀ f : E → ℝ, MemLp f 2 volume →
        let S : E → ℝ := fun x ↦ ∫ y, ρ (x - y) * f y ∂volume
        ContDiff ℝ ∞ S ∧
        (∀ x, |S x| ≤ (C : ℝ) * (eLpNorm f 2 volume).toReal) ∧
        LipschitzWith (C * (eLpNorm f 2 volume).toNNReal) S) :
      let E := EuclideanSpace ℝ (Fin d)
      let μ := volume.restrict (W : Set E)
      let H := Sobolev.h1_subspace W
      Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0,
        ∀ u : H, ‖u‖ ≤ 1 → ∃ f : E → ℝ,
          ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ M) ∧ LipschitzWith L f ∧
          (eLpNorm (fun x ↦ f x - u.val.fst x) 2 μ).toReal ≤ ε := by
  intro E μ H hW hLip ε hε
  obtain ⟨C, hC, hpair⟩ := hR07 hW hLip (ε / 2) (half_pos hε)
  let r : ℝ := ε / (2 * C)
  have hr : 0 < r := div_pos hε (mul_pos two_pos hC)
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨K, hK⟩ := hR10b (b.normed volume) b.contDiff_normed b.hasCompactSupport_normed
  refine ⟨(K : ℝ) * C, mul_nonneg K.coe_nonneg hC.le, K * C.toNNReal, fun u hu ↦ ?_⟩
  exact (hpair u).elim fun F hF ↦ hF.elim fun G hG ↦ by
    let S : E → ℝ := fun x ↦ ∫ y, b.normed volume (x - y) * F y ∂volume
    have hS := hK F hG.1
    have hFC : (eLpNorm F 2 volume).toReal ≤ C :=
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
        (hG.2.2.2.1.trans (mul_le_of_le_one_right hC.le hu))
    have hGC : (eLpNorm G 2 volume).toReal ≤ C :=
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
        (hG.2.2.2.1.trans (mul_le_of_le_one_right hC.le hu))
    have hswap : S = (fun x ↦ ∫ y, b.normed volume y * F (x - y) ∂volume) := by
      funext x
      change (∫ y, b.normed volume (x - y) * F y ∂volume) = _
      rw [← integral_sub_left_eq_self _ volume x]
      simp only [sub_sub_cancel]
    have hSmem : MemLp S 2 volume := hswap.symm ▸ rellichChain_memLp_smoothing F hG.1 b
    refine ⟨S, hS.1, fun x ↦ (hS.2.1 x).trans
      (mul_le_mul_of_nonneg_left hFC K.coe_nonneg), ?_, ?_⟩
    · have hFCnn : (eLpNorm F 2 volume).toNNReal ≤ C.toNNReal := by
        apply NNReal.coe_le_coe.mp
        simpa only [ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ hC.le] using hFC
      exact hS.2.2.weaken (mul_le_mul_of_nonneg_left hFCnn zero_le)
    · have hmoll : (eLpNorm (fun x ↦ S x - F x) 2 volume).toReal ≤ ε / 2 := by
        rw [hswap]
        exact (hR09 F G hG.1 hG.2.1 hG.2.2.1 b).trans
          ((mul_le_mul_of_nonneg_left hGC hr.le).trans_eq (by dsimp [b, r]; field_simp [hC.ne']))
      have hrestrict : (eLpNorm (fun x ↦ S x - F x) 2 μ).toReal ≤
          (eLpNorm (fun x ↦ S x - F x) 2 volume).toReal :=
        ENNReal.toReal_mono (hSmem.sub hG.1).eLpNorm_ne_top
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have htri := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (μ := μ)
        (hSmem.mono_measure Measure.restrict_le_self)
        (hG.1.mono_measure Measure.restrict_le_self) (h := fun x ↦ u.val.fst x) one_le_two
      change (eLpNorm (fun x ↦ S x - u.val.fst x) 2 μ).toReal ≤
        (eLpNorm (fun x ↦ S x - F x) 2 μ).toReal +
        (eLpNorm (fun x ↦ F x - u.val.fst x) 2 μ).toReal at htri
      have herr := hG.2.2.2.2.trans (mul_le_of_le_one_right (half_pos hε).le hu)
      linarith only [htri, hrestrict, hmoll, herr]
end PaperFormalization.Internal

end
