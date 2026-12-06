module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The weighted radial flux is strictly positive for a solution with positive
initial value, obtained by a first-zero argument. -/

set_option autoImplicit false
public section
open Set
open scoped ContDiff
namespace PaperFormalization.Internal


theorem section5_radial_flux_derivative
    (d : ℕ) (hd : 1 ≤ d) (R₀ ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (V : ℝ → ℝ) (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀))
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ x ∈ Ioo 0 R₀,
      deriv (fun y : ℝ => y ^ (d - 1) * (ε + y ^ 2) * deriv V y) x =
        (2 / γ) * x ^ (d - 1) * V x := by
  intro x hx
  have hR₀pos : 0 < R₀ := lt_trans hx.1 hx.2
  have hxinner : x ∈ Ioo (-R₀) R₀ := ⟨by
    calc
      -R₀ < 0 := neg_lt_zero.mpr hR₀pos
      _ < x := hx.1, hx.2⟩
  have hVreg : ContDiffOn ℝ 2 V (Ioo 0 R₀) :=
    hV.mono (fun y hy => ⟨lt_trans (by linarith : -R₀ < 0) hy.1, hy.2⟩)
  have hVderivFull : ContDiffOn ℝ 1 (deriv V) (Ioo (-R₀) R₀) :=
    hV.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hVderiv : ContDiffOn ℝ 1 (deriv V) (Ioo 0 R₀) :=
    hVderivFull.mono (fun y hy => ⟨lt_trans (by linarith : -R₀ < 0) hy.1, hy.2⟩)
  have hV' : DifferentiableAt ℝ V x :=
    (hVreg.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hV'' : DifferentiableAt ℝ (deriv V) x :=
    (hVderiv.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  let p : ℝ → ℝ := fun y => y ^ (d - 1)
  let q : ℝ → ℝ := fun y => ε + y ^ 2
  have hpDiff : DifferentiableAt ℝ p x := by fun_prop
  have hqdiff : DifferentiableAt ℝ q x := by fun_prop
  have hqderiv : deriv q x = 2 * x := by
    dsimp [q]
    rw [deriv_const_add, deriv_fun_pow differentiableAt_id 2]
    simp
  have hflux : deriv (fun y : ℝ => p y * q y * deriv V y) x =
      (deriv (fun y : ℝ => y ^ (d - 1)) x * (ε + x ^ 2) +
        x ^ (d - 1) * deriv (fun y : ℝ => ε + y ^ 2) x) * deriv V x +
        (x ^ (d - 1) * (ε + x ^ 2)) * deriv (deriv V) x := by
    change deriv ((p * q) * deriv V) x = _
    rw [deriv_mul (hpDiff.mul hqdiff) hV'']
    rw [deriv_mul hpDiff hqdiff]
    dsimp [p, q]
  have hq : 0 < ε + x ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg x)
  have hode' := hode x hx
  have hcoeff : deriv (fun y : ℝ => y ^ (d - 1)) x =
      x ^ (d - 1) * ((d : ℝ) - 1) / x := by
    rw [deriv_pow_field]
    by_cases hd1 : d = 1
    · subst d
      norm_num
    · have hd2 : 2 ≤ d := by omega
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      have hexp : d - 1 - 1 = d - 2 := by omega
      have hpow : d - 1 = (d - 2) + 1 := by omega
      rw [hcast, hexp]
      have hxpow : x ^ (d - 1) = x ^ (d - 2) * x := by
        rw [hpow, pow_succ]
      rw [hxpow]
      field_simp [ne_of_gt hx.1]
  rw [hflux, hqderiv, hcoeff]
  have hfactor :
      (x ^ (d - 1) * ((d : ℝ) - 1) / x * (ε + x ^ 2) +
        x ^ (d - 1) * (2 * x)) * deriv V x +
        x ^ (d - 1) * (ε + x ^ 2) * deriv (deriv V) x =
      x ^ (d - 1) * (ε + x ^ 2) *
        (deriv (deriv V) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) * deriv V x -
          2 / (γ * (ε + x ^ 2)) * V x) +
        (2 / γ) * x ^ (d - 1) * V x := by
    field_simp [ne_of_gt hx.1, ne_of_gt hq, ne_of_gt hγ]
    ring
  rw [hfactor, hode']
  ring


theorem section5_radial_positive_initial_strict_increase
    (d : ℕ) (hd : 1 ≤ d) (R₀ ε γ : ℝ) (hR₀ : 0 < R₀)
    (hε : 0 < ε) (hγ : 0 < γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0' : deriv V 0 = 0)
    (hV0 : 0 < V 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ y ∈ Ioo 0 R₀, V 0 < V y := by
  have hVreg : ContDiffOn ℝ 2 V (Ioo 0 R₀) :=
    hV.mono (fun y hy => ⟨lt_trans (by linarith : -R₀ < 0) hy.1, hy.2⟩)
  have hVderivFull : ContDiffOn ℝ 1 (deriv V) (Ioo (-R₀) R₀) :=
    hV.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hVderiv : ContDiffOn ℝ 1 (deriv V) (Ioo 0 R₀) :=
    hVderivFull.mono (fun y hy => ⟨lt_trans (by linarith : -R₀ < 0) hy.1, hy.2⟩)
  have hVcontIcc (b : ℝ) (hbR : b < R₀) : ContinuousOn V (Icc 0 b) := by
    apply hV.continuousOn.mono
    intro z hz
    constructor
    · calc
        -R₀ < 0 := neg_lt_zero.mpr hR₀
        _ ≤ z := hz.1
    · exact lt_of_le_of_lt hz.2 hbR
  have flux_pos (b : ℝ) (hb : 0 < b) (hbR : b < R₀)
      (hpos : ∀ z ∈ Ioo 0 b, 0 < V z) : 0 < deriv V b := by
    let Φ : ℝ → ℝ := fun z => z ^ (d - 1) * (ε + z ^ 2) * deriv V z
    have hVderivcont : ContinuousOn (deriv V) (Icc 0 b) :=
      hVderivFull.continuousOn.mono (by
        intro z hz
        exact ⟨by
          calc -R₀ < 0 := neg_lt_zero.mpr hR₀
               _ ≤ z := hz.1, lt_of_le_of_lt hz.2 hbR⟩)
    have hpcont : ContinuousOn (fun z : ℝ => z ^ (d - 1)) (Icc 0 b) :=
      continuousOn_id.pow (d - 1)
    have hqcont : ContinuousOn (fun z : ℝ => ε + z ^ 2) (Icc 0 b) :=
      continuousOn_const.add (continuousOn_id.pow 2)
    have hΦcont : ContinuousOn Φ (Icc 0 b) := by
      dsimp [Φ]
      exact (hpcont.mul hqcont).mul hVderivcont
    have hΦderiv (z : ℝ) (hz : z ∈ interior (Icc 0 b)) : 0 < deriv Φ z := by
      have hz' : z ∈ Ioo 0 b := by simpa using hz
      have hzR : z ∈ Ioo 0 R₀ := ⟨hz'.1, lt_trans hz'.2 hbR⟩
      have heq := section5_radial_flux_derivative d hd R₀ ε γ hε hγ V hV hode z hzR
      have hzpos : 0 < z := hz'.1
      have hVzpos : 0 < V z := hpos z hz'
      change 0 < deriv Φ z
      rw [show deriv Φ z = deriv (fun y : ℝ => y ^ (d - 1) * (ε + y ^ 2) * deriv V y) z by rfl,
        heq]
      positivity
    have hΦmono : StrictMonoOn Φ (Icc 0 b) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 b) hΦcont hΦderiv
    have hΦzero : Φ 0 = 0 := by
      simp [Φ, hV0']
    have hΦb : 0 < Φ b := by
      have h := hΦmono (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
        (show b ∈ Icc 0 b from ⟨hb.le, le_rfl⟩) hb
      rw [hΦzero] at h
      exact h
    have hfactor : 0 < b ^ (d - 1) * (ε + b ^ 2) := by positivity
    have hprod : 0 < (b ^ (d - 1) * (ε + b ^ 2)) * deriv V b := by
      simpa [Φ] using hΦb
    by_contra hnot
    have hle : deriv V b ≤ 0 := le_of_not_gt hnot
    have hprod' := mul_nonpos_of_nonneg_of_nonpos hfactor.le hle
    linarith
  have hpositive : ∀ y ∈ Ioo 0 R₀, 0 < V y := by
    intro y hy
    by_contra hnot
    have hVy : V y ≤ 0 := le_of_not_gt hnot
    have hycont := hVcontIcc y hy.2
    have hzeroRange : 0 ∈ Icc (V y) (V 0) := ⟨hVy, hV0.le⟩
    obtain ⟨z, hz, hVz⟩ :=
      (intermediate_value_Icc' (le_of_lt hy.1) hycont) hzeroRange
    let Z : Set ℝ := Icc 0 y ∩ {z : ℝ | V z = 0}
    have hZclosed : IsClosed Z := by
      change IsClosed (Icc 0 y ∩ V ⁻¹' ({0} : Set ℝ))
      exact hycont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZcompact : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset hZclosed (by intro z hz; exact hz.1)
    have hZnonempty : Z.Nonempty := ⟨z, hz, hVz⟩
    obtain ⟨c, hcZ, hcmin⟩ := hZcompact.exists_isMinOn hZnonempty continuousOn_id
    have hc0 : 0 < c := by
      rcases lt_or_eq_of_le hcZ.1.1 with hcpos | hceq
      · exact hcpos
      · subst c
        have : V 0 = 0 := hcZ.2
        linarith
    have hcR : c < R₀ := lt_of_le_of_lt hcZ.1.2 hy.2
    have hbefore : ∀ x ∈ Ioo 0 c, 0 < V x := by
      intro x hx
      by_contra hxnot
      have hVx : V x ≤ 0 := le_of_not_gt hxnot
      have hxcont := hVcontIcc x (lt_trans hx.2 hcR)
      have hzeroRange' : 0 ∈ Icc (V x) (V 0) := ⟨hVx, hV0.le⟩
      obtain ⟨z, hzx, hVz⟩ :=
        (intermediate_value_Icc' (le_of_lt hx.1) hxcont) hzeroRange'
      have hzy : z ≤ y := le_trans hzx.2 (le_trans hx.2.le hcZ.1.2)
      have hzZ : z ∈ Z := ⟨⟨hzx.1, hzy⟩, hVz⟩
      have hmin := hcmin hzZ
      change c ≤ z at hmin
      linarith [hmin, hzx.2, hx.2]
    have hVstrict : StrictMonoOn V (Icc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 c) (hVcontIcc c hcR)
      intro x hx
      have hx' : x ∈ Ioo 0 c := by simpa using hx
      exact flux_pos x hx'.1 (lt_trans hx'.2 hcR)
        (fun z hz => hbefore z ⟨hz.1, lt_trans hz.2 hx'.2⟩)
    have hlt := hVstrict (show (0 : ℝ) ∈ Icc 0 c from ⟨le_rfl, hc0.le⟩)
      (show c ∈ Icc 0 c from ⟨hc0.le, le_rfl⟩) hc0
    rw [hcZ.2] at hlt
    linarith
  intro y hy
  have hypos := hpositive y hy
  have hVstrict : StrictMonoOn V (Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y) (hVcontIcc y hy.2)
    intro x hx
    have hx' : x ∈ Ioo 0 y := by simpa using hx
    exact flux_pos x hx'.1 (lt_trans hx'.2 hy.2)
      (fun z hz => hpositive z ⟨hz.1, lt_trans (lt_trans hz.2 hx'.2) hy.2⟩)
  exact hVstrict (show (0 : ℝ) ∈ Icc 0 y from ⟨le_rfl, hy.1.le⟩)
    (show y ∈ Icc 0 y from ⟨hy.1.le, le_rfl⟩) hy.1

end PaperFormalization.Internal
