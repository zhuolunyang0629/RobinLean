module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Section 4 fibre PrimitiveTests

Every smooth interval test of integral zero has a compactly supported primitive
in the same interval. This identifies a function with zero weak derivative as
almost everywhere constant.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem testFunction_lineDeriv_one {I : Opens ℝ}
    (φ : TestFunction I ℝ ⊤) (x : ℝ) :
    (TestFunction.lineDerivCLM ℝ 1 φ : TestFunction I ℝ ⊤) x = deriv φ x := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv]
  rfl

theorem exists_interval_test_integral_one {a b : ℝ} (hab : a < b) :
    ∃ ρ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤, (∫ x, ρ x) = 1 := by
  let c := (a + b) / 2
  obtain ⟨f, hfs, hfc, hfd, hfr, hfv⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_Ioo.mem_nhds (show c ∈ Ioo a b by dsimp [c]; constructor <;> linarith))
  have hfn : ∀ x, 0 ≤ f x := fun x => (hfr (mem_range_self x)).1
  have hpos : 0 < ∫ x, f x :=
    hfd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn
      (show f c ≠ 0 by rw [hfv]; norm_num)
  let ρ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ :=
    ⟨fun x => (∫ x, f x)⁻¹ * f x,
      contDiff_const.mul hfd, hfc.mul_left,
      (tsupport_mul_subset_right).trans hfs⟩
  refine ⟨ρ, ?_⟩
  change (∫ x, (∫ x, f x)⁻¹ * f x) = 1
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

theorem exists_interval_test_primitive {a b : ℝ}
    (φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤)
    (hφ : (∫ x, φ x) = 0) :
    ∃ Φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      ∀ x, (TestFunction.lineDerivCLM ℝ 1 Φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x = φ x := by
  classical
  rcases (tsupport φ).eq_empty_or_nonempty with he | hn
  · have hf : (φ : ℝ → ℝ) = 0 := tsupport_eq_empty_iff.mp he
    refine ⟨0, fun x => ?_⟩
    simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply] using (congrFun hf x).symm
  obtain ⟨r, hr, hrl⟩ := φ.hasCompactSupport.exists_isLeast hn
  obtain ⟨s, hs, hsu⟩ := φ.hasCompactSupport.exists_isGreatest hn
  have hrs : r ≤ s := hrl hs
  have hbounds : Icc r s ⊆ Ioo a b :=
    Icc_subset_Ioo (φ.tsupport_subset hr).1 (φ.tsupport_subset hs).2
  let F : ℝ → ℝ := fun x => ∫ t in r..x, φ t
  have hFder (x : ℝ) : HasDerivAt F (φ x) x :=
    (φ.continuous.integral_hasStrictDerivAt r x).hasDerivAt
  have hFdiff : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hFder x).differentiableAt, ?_⟩
    have hder : deriv F = φ := funext (fun x => (hFder x).deriv)
    rw [hder]
    exact φ.contDiff
  have hFzero (x : ℝ) (hx : x ∉ Icc r s) : F x = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · dsimp [F]
      rw [intervalIntegral.integral_symm]
      have hzero : (∫ t in x..r, φ t) = 0 := by
        calc
          _ = ∫ t in x..r, (0 : ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hx.le
            intro t ht
            exact image_eq_zero_of_notMem_tsupport (fun h => (not_le_of_gt ht.2) (hrl h))
          _ = 0 := intervalIntegral.integral_zero
      rw [hzero, neg_zero]
    · dsimp [F]
      rw [intervalIntegral.integral_of_le (hrs.trans hx.le), ← integral_Icc_eq_integral_Ioc]
      calc
        _ = ∫ t, φ t := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro t ht
          apply image_eq_zero_of_notMem_tsupport
          intro h
          exact ht ⟨hrl h, (hsu h).trans hx.le⟩
        _ = 0 := hφ
  have hsupp : tsupport F ⊆ Icc r s := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    exact hx (hFzero x h)
  let Φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ :=
    ⟨F, hFdiff, isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsupp,
      hsupp.trans hbounds⟩
  refine ⟨Φ, fun x => ?_⟩
  rw [testFunction_lineDeriv_one]
  exact (hFder x).deriv

theorem ae_const_of_interval_weak_derivative_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b))
    (hzero : ∀ η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ x, (TestFunction.lineDerivCLM ℝ 1 η : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x * f x) = 0) :
    ∃ c : ℝ, f =ᵐ[volume.restrict (Ioo a b)] (fun _ => c) := by
  obtain ⟨ρ, hρ⟩ := exists_interval_test_integral_one hab
  let c : ℝ := ∫ x, ρ x * f x
  have hint (φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) : Integrable (fun x => φ x * f x) :=
    φ.integrable_smul hf.locallyIntegrableOn
  have hintφ (φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) : Integrable φ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hpair (φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) :
      (∫ x, φ x * f x) = (∫ x, φ x) * c := by
    let g : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := φ - (∫ x, φ x) • ρ
    have hg : (∫ x, g x) = 0 := by
      change (∫ x, φ x - (∫ x, φ x) * ρ x) = 0
      rw [integral_sub (hintφ φ) ((hintφ ρ).const_mul _), integral_const_mul,
        hρ, mul_one, sub_self]
    obtain ⟨Φ, hΦ⟩ := exists_interval_test_primitive g hg
    have h := hzero Φ
    simp_rw [hΦ] at h
    have heq : (fun x => g x * f x) =
        (fun x => φ x * f x - (∫ x, φ x) * (ρ x * f x)) := by
      funext x
      change (φ x - (∫ x, φ x) * ρ x) * f x = _
      ring
    rw [heq, integral_sub (hint φ) ((hint ρ).const_mul _), integral_const_mul] at h
    exact sub_eq_zero.mp h
  have hloc : LocallyIntegrableOn (fun x => f x - c) (Ioo a b) volume :=
    hf.locallyIntegrableOn.sub (locallyIntegrableOn_const c)
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · refine ⟨c, (ae_restrict_iff' measurableSet_Ioo).2 ?_⟩
    filter_upwards [h] with x hx hxi
    exact sub_eq_zero.mp (hx hxi)
  · intro g hg hgc hgs
    let φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := ⟨g, hg, hgc, hgs⟩
    change (∫ x, φ x * (f x - c)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (hint φ) ((hintφ φ).mul_const c), integral_mul_const, hpair, sub_self]

end PaperFormalization.Internal
