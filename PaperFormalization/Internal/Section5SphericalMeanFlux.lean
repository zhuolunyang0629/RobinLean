module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5 weak radial flux ODE

A compactly supported weak radial identity determines the classical derivative
of the weighted radial flux at every positive interior radius.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology Interval

namespace PaperFormalization.Internal

theorem section5_flux_of_weak_radial
    (d : ℕ) (R ε γ : ℝ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R) R))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 R →
      (∫ r in Ioo (0 : ℝ) R,
        r ^ (d - 1) * (ε + r ^ 2) * deriv V r * deriv η r) +
      (∫ r in Ioo (0 : ℝ) R, (2 / γ) * r ^ (d - 1) * V r * η r) = 0) :
    ∀ r ∈ Ioo 0 R,
      deriv (fun s : ℝ => s ^ (d - 1) * (ε + s ^ 2) * deriv V s) r =
        (2 / γ) * r ^ (d - 1) * V r := by
  let U : Set ℝ := Ioo 0 R
  let F : ℝ → ℝ := fun s => s ^ (d - 1) * (ε + s ^ 2) * deriv V s
  let Q : ℝ → ℝ := fun s => (2 / γ) * s ^ (d - 1) * V s
  let G : ℝ → ℝ := fun s => deriv F s - Q s
  have hUopen : IsOpen U := isOpen_Ioo
  have hUsub : U ⊆ Ioo (-R) R := by
    intro x hx
    exact ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hVpos : ContDiffOn ℝ 2 V U := hV.mono hUsub
  have hVderiv : ContDiffOn ℝ 1 (deriv V) U :=
    hVpos.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hpow : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (d - 1)) U := by
    exact (contDiff_id.pow (d - 1)).contDiffOn.of_le
      (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hcoef : ContDiffOn ℝ 1 (fun s : ℝ => ε + s ^ 2) U := by
    exact (contDiff_const.add (contDiff_id.pow 2)).contDiffOn.of_le
      (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hF : ContDiffOn ℝ 1 F U := by
    dsimp [F]
    exact (hpow.mul hcoef).mul hVderiv
  have hFderiv : ContDiffOn ℝ 0 (deriv F) U :=
    hF.deriv_of_isOpen isOpen_Ioo (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  have hQc : ContinuousOn Q U := by
    dsimp [Q]
    exact ((continuousOn_const.mul (continuousOn_id.pow (d - 1))).mul
      hVpos.continuousOn)
  have hGc : ContinuousOn G U := by
    dsimp [G]
    exact hFderiv.continuousOn.sub hQc
  have hGloc : LocallyIntegrableOn G U volume :=
    hGc.locallyIntegrableOn hUopen.measurableSet
  have hFderivLoc : LocallyIntegrableOn (deriv F) U volume :=
    hFderiv.continuousOn.locallyIntegrableOn hUopen.measurableSet
  have hQLoc : LocallyIntegrableOn Q U volume :=
    hQc.locallyIntegrableOn hUopen.measurableSet
  have hDist : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → ∫ x, g x • G x ∂volume = 0 := by
    intro g hg hgc hgs
    let I : TopologicalSpace.Opens ℝ := ⟨U, hUopen⟩
    let φ : TestFunction I ℝ ⊤ := ⟨g, hg, hgc, hgs⟩
    have hφ : (φ : ℝ → ℝ) = g := rfl
    have hFDInt : Integrable (fun x => deriv F x * g x) volume := by
      simpa only [hφ, smul_eq_mul, mul_comm] using φ.integrable_smul hFderivLoc
    have hQInt : Integrable (fun x => Q x * g x) volume := by
      simpa only [hφ, smul_eq_mul, mul_comm] using φ.integrable_smul hQLoc
    have hweak0 :
        (∫ x in U, F x * deriv g x ∂volume) +
          ∫ x in U, Q x * g x ∂volume = 0 := by
      simpa only [U, F, Q] using hweak g hg hgc hgs
    have hA : ∫ x in U, F x * deriv g x ∂volume =
        ∫ x, F x * deriv g x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport (deriv g) := fun h => hx (hgs (tsupport_deriv_subset h))
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hB : ∫ x in U, Q x * g x ∂volume =
        ∫ x, Q x * g x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport g := fun h => hx (hgs h)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hweakFull :
        (∫ x, F x * deriv g x ∂volume) +
          ∫ x, Q x * g x ∂volume = 0 := by
      calc
        _ = (∫ x in U, F x * deriv g x ∂volume) +
              ∫ x in U, Q x * g x ∂volume := by rw [hA.symm, hB.symm]
        _ = 0 := hweak0
    have hparts :
        (∫ x, F x * deriv g x ∂volume) =
          -(∫ x, deriv F x * g x ∂volume) := by
      rcases (tsupport g).eq_empty_or_nonempty with hempty | hn
      · have hg0 : g = 0 := tsupport_eq_empty_iff.mp hempty
        simp [hg0]
      · obtain ⟨a₀, ha₀, ha_min⟩ := hgc.exists_isLeast hn
        obtain ⟨b₀, hb₀, hb_max⟩ := hgc.exists_isGreatest hn
        have ha₀pos : 0 < a₀ := (hgs ha₀).1
        have hb₀R : b₀ < R := (hgs hb₀).2
        let a : ℝ := a₀ / 2
        let b : ℝ := (b₀ + R) / 2
        have ha : 0 < a := by dsimp [a]; linarith
        have hab : a < b := by dsimp [a, b]; nlinarith [ha_min hb₀]
        have hb : b < R := by dsimp [b]; linarith
        have hIccU : Icc a b ⊆ U := by
          intro x hx
          exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
        have htsub : tsupport g ⊆ Icc a b := by
          intro x hx
          constructor
          · have hax := ha_min hx
            dsimp [a]
            linarith
          · have hxb := hb_max hx
            dsimp [b]
            linarith
        have haout : a ∉ tsupport g := by
          intro hx
          have hax := ha_min hx
          dsimp [a] at hax
          linarith
        have hbout : b ∉ tsupport g := by
          intro hx
          have hxb := hb_max hx
          dsimp [b] at hxb
          linarith
        have hga : g a = 0 := image_eq_zero_of_notMem_tsupport haout
        have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport hbout
        have hwhole1 : ∫ x, F x * deriv g x ∂volume =
            ∫ x in Icc a b, F x * deriv g x ∂volume := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hnot : x ∉ tsupport (deriv g) := fun h => hx (htsub (tsupport_deriv_subset h))
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        have hwhole2 : ∫ x, deriv F x * g x ∂volume =
            ∫ x in Icc a b, deriv F x * g x ∂volume := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hnot : x ∉ tsupport g := fun h => hx (htsub h)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        have hIcc1 : ∫ x in Icc a b, F x * deriv g x ∂volume =
            ∫ x in a..b, F x * deriv g x ∂volume := by
          calc
            _ = ∫ x in Ioc a b, F x * deriv g x ∂volume := integral_Icc_eq_integral_Ioc
            _ = ∫ x in a..b, F x * deriv g x ∂volume :=
              (intervalIntegral.integral_of_le hab.le).symm
        have hIcc2 : ∫ x in Icc a b, deriv F x * g x ∂volume =
            ∫ x in a..b, deriv F x * g x ∂volume := by
          calc
            _ = ∫ x in Ioc a b, deriv F x * g x ∂volume := integral_Icc_eq_integral_Ioc
            _ = ∫ x in a..b, deriv F x * g x ∂volume :=
              (intervalIntegral.integral_of_le hab.le).symm
        have hFcc : ContinuousOn F [[a, b]] := by
          apply hF.continuousOn.mono
          intro x hx
          have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab.le] using hx
          exact hIccU hx'
        have hGcc : ContinuousOn g [[a, b]] := by
          exact hg.continuous.continuousOn.mono (by intro x hx; exact Set.mem_univ x)
        have hFderivInt : IntervalIntegrable (deriv F) volume a b := by
          apply ContinuousOn.intervalIntegrable_of_Icc hab.le
          apply hFderiv.continuousOn.mono hIccU
        have hgderivInt : IntervalIntegrable (deriv g) volume a b :=
          (hg.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ ∞)).intervalIntegrable a b
        have hFda (x : ℝ) (hx : x ∈ U) : HasDerivAt F (deriv F x) x := by
          have hd : DifferentiableAt ℝ F x :=
            (hF.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0) x hx).differentiableAt
              (isOpen_Ioo.mem_nhds hx)
          exact hd.hasDerivAt
        have hgda (x : ℝ) : HasDerivAt g (deriv g x) x :=
          (hg.differentiable (by norm_num : (∞ : ℕ∞ω) ≠ 0) x).hasDerivAt
        have hparts' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (u := F) (u' := deriv F) (v := g) (v' := deriv g) hFcc hGcc
          (fun x hx => hFda x (by
            have hx' : x ∈ Ioo a b := by
              simpa [min_eq_left hab.le, max_eq_right hab.le] using hx
            exact hIccU ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩))
          (fun x _ => hgda x) hFderivInt hgderivInt
        have hpartsInterval :
            (∫ x in a..b, F x * deriv g x ∂volume) =
              -(∫ x in a..b, deriv F x * g x ∂volume) := by
          rw [hparts']
          simp [hga, hgb]
        calc
          _ = ∫ x in Icc a b, F x * deriv g x ∂volume := hwhole1
          _ = ∫ x in a..b, F x * deriv g x ∂volume := hIcc1
          _ = -(∫ x in a..b, deriv F x * g x ∂volume) := hpartsInterval
          _ = -(∫ x in Icc a b, deriv F x * g x ∂volume) := by rw [hIcc2]
          _ = -(∫ x, deriv F x * g x ∂volume) := by rw [hwhole2]
    have hsum :
        (∫ x, deriv F x * g x ∂volume) -
          (∫ x, Q x * g x ∂volume) = 0 := by
      linarith [hweakFull, hparts]
    have hfun : (fun x => g x * G x) =
        (fun x => deriv F x * g x - Q x * g x) := by
      funext x
      dsimp [G]
      ring
    calc
      _ = ∫ x, g x * G x ∂volume := by simp only [smul_eq_mul]
      _ = (∫ x, deriv F x * g x ∂volume) -
            (∫ x, Q x * g x ∂volume) := by
          rw [hfun, integral_sub hFDInt hQInt]
      _ = 0 := hsum
  have hAE := hUopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hGloc hDist
  have hAErest : G =ᵐ[volume.restrict U] (fun _ => 0) := by
    apply (ae_restrict_iff' hUopen.measurableSet).2
    filter_upwards [hAE] with x hx hxU
    exact hx hxU
  have hEq := MeasureTheory.Measure.eqOn_of_ae_eq hAErest hGc continuousOn_const
    (Ioo_subset_closure_interior)
  intro r hr
  have hrEq := hEq hr
  dsimp [G, F, Q] at hrEq
  exact sub_eq_zero.mp hrEq


end PaperFormalization.Internal

end
