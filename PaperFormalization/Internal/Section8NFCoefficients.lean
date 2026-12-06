module

public import PaperFormalization.Internal.Section8NFBounds
public import PaperFormalization.Internal.Section3NeumannFormBounds
public import PaperFormalization.Internal.Section3NeumannFormData
public import PaperFormalization.Internal.Section3PatchGeometry
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3HolderNorm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, NF-V T1: the packaged coefficient bounds

Variable analogue of `section3_neumann_form_coefficients`: continuity, measurability, ellipticity,
bounds and Lipschitz/Hölder bounds of the coefficients `A = section3NFCoeffA`, `B = s8NFDrift`, `b = -B`,
`c = s8NFZeroth`, `F = s8NFFlux`, `f = s8NFSource`, with `ν, K` depending only on
`(n, β, γ₀, Λ, R, c₁, c₂)` (chosen before `ε`, the chart, the bonding `Γ` and the datum). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

section S8NFMain

/-- NF-V T1. The variable Neumann-form coefficients with constants before `ε`, `Γ` and `g`. -/
theorem s8_neumann_form_coefficients (n : ℕ) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (γ₀ Λ R c₁ c₂ : ℝ) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ν K : ℝ, 0 < ν ∧ 0 < K ∧
    ∀ (ε : ℝ), 0 < ε →
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      section3_graph_geometry R c₁ c₂ h →
    ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      s8FaceBonding R γ₀ Λ Γ →
      (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (⊤ : ℝ≥0∞)) →
    ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      let r := section3Scale ε ξ
      ‖ξ‖ + 2 * r ≤ R →
      let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
      let D : ℝ≥0∞ := ∑ i : Fin 2,
        (section3SupNorm (Metric.ball 0 2) (fun z' => g i (ξ + r • z')) +
          section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g i (ξ + r • z')))
      let A := section3NFCoeffA ε h Q ξ r
      let B := s8NFDrift Γ h Q ξ r
      let b := fun z => -s8NFDrift Γ h Q ξ r z
      let c := s8NFZeroth Γ h Q ξ r
      let F := s8NFFlux Γ h g Q ξ r
      let f := s8NFSource Γ h g Q ξ r
      ContinuousOn A P ∧ ContinuousOn B P ∧ ContinuousOn F P ∧
      AEStronglyMeasurable b (volume.restrict P) ∧
      AEStronglyMeasurable c (volume.restrict P) ∧
      AEStronglyMeasurable f (volume.restrict P) ∧
      (∀ z ∈ P, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) ∧
      (∀ z ∈ P, ‖B z‖ ≤ K ∧ ‖b z‖ ≤ K ∧ |c z| ≤ K) ∧
      (∀ z ∈ P, ∀ y ∈ P, ‖A z - A y‖ ≤ K * ‖z - y‖ ∧ ‖B z - B y‖ ≤ K * ‖z - y‖) ∧
      (∀ z ∈ P, ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal K * D ∧
        ENNReal.ofReal |f z| ≤ ENNReal.ofReal K * D) ∧
      (∀ z ∈ P, ∀ y ∈ P, z ≠ y →
        ENNReal.ofReal (‖F z - F y‖ / dist z y ^ (β : ℝ)) ≤ ENNReal.ofReal K * D) := by
  obtain ⟨κ₁, κ₂, hκ₁, hκ₁₂, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  have hσ0 : 0 ≤ (1 + c₂) / γ₀ := by positivity
  have hL0 : 0 ≤ c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2 := by positivity
  have hKA0 : 0 ≤ κ₂ / 2 * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2 := by positivity
  have hKAl0 : 0 ≤ 6 * c₂ * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2 +
      2 * (κ₂ / 2) * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) *
    (3 * c₂ * (6 * c₂) / (κ₁ / 2) ^ 2 + (3 * c₂ * (R / 2) + 6 * c₂) / (κ₁ / 2) +
      6 * c₂ / (κ₁ / 2) ^ 2) := by positivity
  have hν0 : 0 < κ₁ / 2 / (1 + 3 * c₂ + κ₂ / 2) ^ 2 := by positivity
  -- the four bonding-dependent constants (σ = (1 + c₂)/γ₀, L = c₂/γ₀ + (1 + c₂)|Λ|/γ₀²)
  have hT1 : 0 ≤ R / 2 * ((1 + c₂) / γ₀) := by positivity
  have hT3 : 0 ≤ (1 + c₂) / γ₀ + (c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2) * (R / 2) ^ 2 := by
    positivity
  have hT4 : 0 ≤ ((1 + c₂) / γ₀ / 2 + (c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2) * (R / 2) ^ 2) *
      (4 + R) + R / 2 * ((1 + c₂) / γ₀) := by positivity
  obtain ⟨Kσ, hKσ⟩ : ∃ Kσ : ℝ, Kσ = R / 2 * ((1 + c₂) / γ₀) + (1 + c₂) / γ₀ +
      ((1 + c₂) / γ₀ + (c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2) * (R / 2) ^ 2) +
      (((1 + c₂) / γ₀ / 2 + (c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2) * (R / 2) ^ 2) * (4 + R) +
        R / 2 * ((1 + c₂) / γ₀)) := ⟨_, rfl⟩
  set mi : ℝ := 1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2) with hmi
  set KA : ℝ := κ₂ / 2 * mi ^ 2 with hKA
  set KAl : ℝ := 6 * c₂ * mi ^ 2 + 2 * (κ₂ / 2) * mi *
    (3 * c₂ * (6 * c₂) / (κ₁ / 2) ^ 2 + (3 * c₂ * (R / 2) + 6 * c₂) / (κ₁ / 2) +
      6 * c₂ / (κ₁ / 2) ^ 2) with hKAl
  have hK0 : 0 < 1 + KA + KAl + Kσ := by linarith
  refine ⟨κ₁ / 2 / (1 + 3 * c₂ + κ₂ / 2) ^ 2, 1 + KA + KAl + Kσ, hν0, hK0, ?_⟩
  intro ε hε Q h hg Γ g hΓ0 hgH ξ hξ r hlegal P D A B b c F f
  have hΓ : s8FaceBonding R γ₀ |Λ| Γ := s8FaceBonding_mono (le_abs_self Λ) hΓ0
  obtain ⟨hr, -, -, hrR, hball, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r := fun t ht => (hthick t ht).1
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hPo : IsOpen P := section3NF_slab_isOpen Q r
  have hPm : MeasurableSet P := hPo.measurableSet
  obtain ⟨hAb, hAl⟩ := section3NFCoeffA_props (ε := ε) hr hrR hc₂ hκ₁ hg Q hball hsix htwo
  have hK1 : KA ≤ 1 + KA + KAl + Kσ := by linarith
  have hK2 : KAl ≤ 1 + KA + KAl + Kσ := by linarith
  have hK3 : Kσ ≤ 1 + KA + KAl + Kσ := by linarith
  have hr2 : r ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hrσ : r * ((1 + c₂) / γ₀) ≤ Kσ := by
    have := mul_le_mul_of_nonneg_right hrR hσ0
    linarith
  have hσK : (1 + c₂) / γ₀ ≤ Kσ := by linarith
  have hBc : ∀ z ∈ P, ∀ y ∈ P, ‖B z - B y‖ ≤ Kσ * ‖z - y‖ := by
    intro z hz y hy
    refine (s8NFDrift_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left hr2 hL0
    linarith
  have hlam : ContinuousOn (section3LocalChartLam Q r) P :=
    section3NF_continuousOn_of_lip (K := 1 / (2 * r)) fun z _ y _ => by
      rw [Real.norm_eq_abs]
      calc _ ≤ ‖z - y‖ / (2 * r) := section3LocalChartLam_sub_abs_le hr Q z y
        _ = 1 / (2 * r) * ‖z - y‖ := by ring
  have hs : ∀ i, ContinuousOn (s8NFArea Γ h Q ξ r i) P := fun i =>
    section3NF_continuousOn_of_lip (K := (c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2) * r)
      fun z hz y hy => by
        rw [Real.norm_eq_abs]; exact s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy i
  have hpt : ContinuousOn (section3LocalChartPoint Q ξ r) P :=
    section3NF_continuousOn_of_lip (K := r) fun z _ y _ =>
      section3LocalChartPoint_sub_norm_le hr Q ξ z y
  have hgc : ∀ i, ContinuousOn (section3NFData g Q ξ r i) P := fun i =>
    (section3NF_continuousOn_of_holderNorm β hβ0 _ (g i) (hgH i)).comp hpt
      (fun z hz => hball (section3LocalChartPoint_mem hr Q ξ hz))
  have hBcont : ContinuousOn B P := section3NF_continuousOn_of_lip hBc
  refine ⟨section3NF_continuousOn_of_lip (fun z hz y hy => hAl z hz y hy), hBcont, ?_, ?_, ?_,
    ?_, fun z hz => ⟨(hAb z hz).1.trans hK1, (hAb z hz).2⟩, fun z hz => ?_,
    fun z hz y hy => ⟨(hAl z hz y hy).trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)),
      (hBc z hz y hy).trans (mul_le_mul_of_nonneg_right hK3 (norm_nonneg _))⟩,
    fun z hz => ?_, fun z hz y hy hzy => ?_⟩
  · show ContinuousOn (s8NFFlux Γ h g Q ξ r) P
    unfold s8NFFlux
    exact (continuousOn_const.mul (((hlam.mul (hs 0)).mul (hgc 0)).sub
      (((continuousOn_const.sub hlam).mul (hs 1)).mul (hgc 1)))).smul continuousOn_const
  · exact hBcont.neg.aestronglyMeasurable hPm
  · show AEStronglyMeasurable (s8NFZeroth Γ h Q ξ r) (volume.restrict P)
    unfold s8NFZeroth
    exact ((((hs 0).add (hs 1)).div_const 2).neg).aestronglyMeasurable hPm
  · show AEStronglyMeasurable (s8NFSource Γ h g Q ξ r) (volume.restrict P)
    unfold s8NFSource
    exact (((((hs 0).mul (hgc 0)).add ((hs 1).mul (hgc 1))).div_const 2).neg).aestronglyMeasurable
      hPm
  · have hBK : ‖B z‖ ≤ 1 + KA + KAl + Kσ :=
      (s8NFDrift_norm_le hr hc₂ hγ₀ hg hΓ Q hball hz).trans (hrσ.trans hK3)
    refine ⟨hBK, ?_, ?_⟩
    · show ‖-s8NFDrift Γ h Q ξ r z‖ ≤ _
      rw [norm_neg]; exact hBK
    · exact (s8NFZeroth_abs_le hr hc₂ hγ₀ hg hΓ Q hball hz).trans (hσK.trans hK3)
  · refine ⟨section3NF_ennreal_bound hK0 fun hfin => ?_,
      section3NF_ennreal_bound hK0 fun hfin => ?_⟩
    · have h0 := section3NFData_abs_le g Q ξ r 0 (hfin 0).1 hz
      have h1 := section3NFData_abs_le g Q ξ r 1 (hfin 1).1 hz
      have hF := s8NFFlux_norm_le hr hc₂ hγ₀ hg hΓ Q hball hz h0 h1
      exact section3NF_arith_lin (c := r * ((1 + c₂) / γ₀)) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hF
        (hrσ.trans hK3) hK0.le
    · have h0 := section3NFData_abs_le g Q ξ r 0 (hfin 0).1 hz
      have h1 := section3NFData_abs_le g Q ξ r 1 (hfin 1).1 hz
      have hf := s8NFSource_abs_le hr hc₂ hγ₀ hg hΓ Q hball hz h0 h1
      exact section3NF_arith_lin (c := (1 + c₂) / γ₀) ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hf
        (hσK.trans hK3) hK0.le
  · refine section3NF_ennreal_bound hK0 fun hfin => ?_
    have h0 := section3NFData_abs_le g Q ξ r 0 (hfin 0).1 hz
    have h1 := section3NFData_abs_le g Q ξ r 1 (hfin 1).1 hz
    have hH0 := section3NFData_sub_le β g Q ξ r 0 (hfin 0).2 hz hy
    have hH1 := section3NFData_sub_le β g Q ξ r 1 (hfin 1).2 hz hy
    have hF := s8NFFlux_sub_le β hr hc₂ hγ₀ hg hΓ Q hball hz hy h0 h1 hH0 hH1
    have hd : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    have he : 0 < ‖z - y‖ ^ (β : ℝ) := Real.rpow_pos_of_pos hd _
    have hdX : ‖z - y‖ ≤ (4 + R) * ‖z - y‖ ^ (β : ℝ) :=
      section3NF_le_mul_rpow hd.le (section3NF_slab_sub_norm_le hrR Q hz hy) (by linarith)
        (by exact_mod_cast hβ0) (by exact_mod_cast hβ1.le)
    have harith := s8NF_arith_holder (σ := (1 + c₂) / γ₀)
      (L := c₂ / γ₀ + (1 + c₂) * |Λ| / γ₀ ^ 2)
      (S0 := (section3SupNorm (Metric.ball 0 2) (fun z' => g 0 (ξ + r • z'))).toReal)
      (S1 := (section3SupNorm (Metric.ball 0 2) (fun z' => g 1 (ξ + r • z'))).toReal)
      (H0 := (section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g 0 (ξ + r • z'))).toReal)
      (H1 := (section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g 1 (ξ + r • z'))).toReal)
      hσ0 hL0 hr.le hrR ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg hd.le he.le hdX
    rw [dist_eq_norm, div_le_iff₀ he]
    refine hF.trans (harith.trans ?_)
    apply mul_le_mul_of_nonneg_right _ he.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith

end S8NFMain

end PaperFormalization.Internal

end
