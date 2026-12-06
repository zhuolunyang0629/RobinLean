module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Matrix Hölder estimate (GT 8.36 route): one exponent step of the matrix Hölder iteration

The localised function `v = ηu` on a collar shape `K` (after localisation) solves the fixed-shape Dong–Li problem with flux
`F = u∇η ∈ L^∞`, source `g = -∇u·∇η` and boundary datum `ℓ = 1_Γ ηq`; if `∇u ∈ L^{p₀}` on the support of
`∇η` and `pn/(p+n) ≤ p₀`, the fixed-shape Dong–Li estimate at exponent `p` bounds `‖∇v‖_{L^p(K)}`, hence `‖∇u‖_{L^p}` where `η = 1`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- `L^p` bound of the flux `a ∇η` supported in `S`. -/
theorem section2_matrix_holder_flux_bound {n : ℕ} {μ : Measure (𝔼 n)} {S : Set (𝔼 n)}
    (a : 𝔼 n → ℝ) (Dη : 𝔼 n → 𝔼 n) {Ku L : ℝ}
    (ham : AEStronglyMeasurable a μ) (hDm : AEStronglyMeasurable Dη μ)
    (ha : ∀ᵐ x ∂μ.restrict S, |a x| ≤ Ku) (hD : ∀ x, ‖Dη x‖ ≤ L) (hD0 : ∀ x, x ∉ S → Dη x = 0)
    (pe : ℝ≥0∞) :
    eLpNorm (fun x => a x • Dη x) pe μ ≤ μ S ^ pe.toReal⁻¹ * ENNReal.ofReal (Ku * L) := by
  have hm : AEStronglyMeasurable (fun x => a x • Dη x) μ := ham.smul hDm
  have hsupp : Function.support (fun x => a x • Dη x) ⊆ S := by
    intro x hx
    by_contra h
    exact hx (by simp only [hD0 x h, smul_zero])
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  have h := eLpNorm_le_of_ae_bound (p := pe) (μ := μ.restrict S) hm.restrict (C := Ku * L) (by
    filter_upwards [ha] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hx (hD x) (norm_nonneg _) ((abs_nonneg _).trans hx))
  rwa [Measure.restrict_apply_univ] at h

/-- `L^s` bound of the source `-∇u·∇η` supported in `S`, from an `L^q` bound of `∇u` on `S`, `s ≤ q`. -/
theorem section2_matrix_holder_source_bound {n : ℕ} {μ : Measure (𝔼 n)} {S : Set (𝔼 n)}
    (G Dη : 𝔼 n → 𝔼 n) {L : ℝ}
    (hGm : AEStronglyMeasurable G μ) (hDm : AEStronglyMeasurable Dη μ)
    (hD : ∀ x, ‖Dη x‖ ≤ L) (hD0 : ∀ x, x ∉ S → Dη x = 0) {s q : ℝ≥0∞} (hsq : s ≤ q) :
    eLpNorm (fun x => -inner ℝ (G x) (Dη x)) s μ ≤
      ENNReal.ofReal L * (eLpNorm G q (μ.restrict S) * μ S ^ (1 / s.toReal - 1 / q.toReal)) := by
  have hm : AEStronglyMeasurable (fun x => -inner ℝ (G x) (Dη x)) μ := (hGm.inner hDm).neg
  have hsupp : Function.support (fun x => -inner ℝ (G x) (Dη x)) ⊆ S := by
    intro x hx
    by_contra h
    exact hx (by simp only [hD0 x h, inner_zero_right, neg_zero])
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  calc eLpNorm (fun x => -inner ℝ (G x) (Dη x)) s (μ.restrict S)
      ≤ ENNReal.ofReal L * eLpNorm G s (μ.restrict S) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict (ae_of_all _ fun x => ?_) s
        rw [norm_neg, Real.norm_eq_abs]
        calc |inner ℝ (G x) (Dη x)| ≤ ‖G x‖ * ‖Dη x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖G x‖ * L := mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _)
          _ = L * ‖G x‖ := mul_comm _ _
    _ ≤ _ := by
        gcongr
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsq hGm.restrict (μ := μ.restrict S)
        rwa [Measure.restrict_apply_univ] at h

/-- One exponent step (the iteration lemma): the localised function `v = ηu` on the shape `K`, with
flux `a ∇η` (`|a| ≤ Ku` on `S ⊇ supp ∇η`), source `-G·∇η` (`G ∈ L^{p₀}(K ∩ S)`, `pn/(p+n) ≤ p₀`) and
boundary datum `ℓ`, has `∇v ∈ L^p(K)` with the fixed-shape Dong–Li bound. -/
theorem section2_matrix_holder_step {n : ℕ} {K : 𝒪 n} {p N : ℝ}
    (hN : section2_matrix_e1_grad_bound n p K N) {p₀ : ℝ} (hs0 : 0 < p * n / (p + n))
    (hp₀ : p * n / (p + n) ≤ p₀) {S : Set (𝔼 n)} (hSfin : volume S < ⊤)
    (v : ↥(Sobolev.h1_subspace K)) (a η ℓ : 𝔼 n → ℝ) (G : 𝔼 n → 𝔼 n) {Ku L : ℝ}
    (ham : AEStronglyMeasurable a (volume.restrict (K : Set (𝔼 n))))
    (hGm : AEStronglyMeasurable G (volume.restrict (K : Set (𝔼 n))))
    (hηc : Continuous (gradient η))
    (ha : ∀ᵐ x ∂(volume.restrict (K : Set (𝔼 n))).restrict S, |a x| ≤ Ku)
    (hdη : ∀ x, ‖gradient η x‖ ≤ L) (hdη0 : ∀ x, x ∉ S → gradient η x = 0)
    (hG : MemLp G (ENNReal.ofReal p₀) ((volume.restrict (K : Set (𝔼 n))).restrict S))
    (hℓ : MemLp ℓ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (K : Set (𝔼 n)))))
    (hid : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        (∫ x, inner ℝ (a x • gradient η x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) -
        (∫ x, inner ℝ (G x) (gradient η x) * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
        ∫ x, ℓ x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n)))) :
    MemLp (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
    eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ≤
      ENNReal.ofReal N * ((volume.restrict (K : Set (𝔼 n))) S ^ (ENNReal.ofReal p).toReal⁻¹ *
          ENNReal.ofReal (Ku * L) +
        ENNReal.ofReal L * (eLpNorm G (ENNReal.ofReal p₀) ((volume.restrict (K : Set (𝔼 n))).restrict S) *
          (volume.restrict (K : Set (𝔼 n))) S ^
            (1 / (ENNReal.ofReal (p * n / (p + n))).toReal - 1 / (ENNReal.ofReal p₀).toReal)) +
        eLpNorm ℓ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n))))) := by
  set μK := volume.restrict (K : Set (𝔼 n)) with hμK
  have hDm : AEStronglyMeasurable (gradient η) μK := hηc.aestronglyMeasurable
  have hμS : μK S < ⊤ := (Measure.restrict_apply_le _ _).trans_lt hSfin
  have hFb := section2_matrix_holder_flux_bound (μ := μK) a (gradient η) ham hDm ha hdη hdη0
    (ENNReal.ofReal p)
  have hsq : ENNReal.ofReal (p * n / (p + n)) ≤ ENNReal.ofReal p₀ := ENNReal.ofReal_le_ofReal hp₀
  have hgb := section2_matrix_holder_source_bound (μ := μK) G (gradient η) hGm hDm hdη hdη0 hsq
  have hexp : 0 ≤ 1 / (ENNReal.ofReal (p * n / (p + n))).toReal - 1 / (ENNReal.ofReal p₀).toReal := by
    rw [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal (hs0.le.trans hp₀), sub_nonneg]
    exact one_div_le_one_div_of_le hs0 hp₀
  have hFm : MemLp (fun x => a x • gradient η x) (ENNReal.ofReal p) μK :=
    hFb.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hμS.ne) ENNReal.ofReal_lt_top)
  have hgm : MemLp (fun x => -inner ℝ (G x) (gradient η x)) (ENNReal.ofReal (p * n / (p + n))) μK :=
    hgb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hG.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg hexp hμS.ne)))
  have hid' : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂μK) =
        (∫ x, inner ℝ (a x • gradient η x) (gradient ψ x) ∂μK) +
        (∫ x, -inner ℝ (G x) (gradient η x) * ψ x ∂μK) +
        ∫ x, ℓ x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n))) := by
    intro ψ hψ
    rw [hid ψ hψ]
    have hneg : (fun x => -inner ℝ (G x) (gradient η x) * ψ x) =
        fun x => -(inner ℝ (G x) (gradient η x) * ψ x) := by
      funext x
      ring
    rw [hneg, integral_neg]
    ring
  obtain ⟨h1, h2⟩ := hN v _ _ ℓ hFm hgm hℓ hid'
  refine ⟨h1, h2.trans ?_⟩
  gcongr

/-- Where `η = 1` and `∇η = 0`, the localised gradient `η∇u + u∇η` is `∇u`. -/
theorem section2_matrix_holder_restrict_grad {n : ℕ} {K : 𝒪 n} {pe : ℝ≥0∞}
    (v : ↥(Sobolev.h1_subspace K)) (a η : 𝔼 n → ℝ) (G : 𝔼 n → 𝔼 n) {S' : Set (𝔼 n)}
    (hS' : MeasurableSet S')
    (hv : (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (K : Set (𝔼 n))]
      fun x => η x • G x + a x • gradient η x)
    (hη1 : ∀ x ∈ S', η x = 1) (hdη1 : ∀ x ∈ S', gradient η x = 0)
    (hvm : MemLp (v.val.snd : 𝔼 n → 𝔼 n) pe (volume.restrict (K : Set (𝔼 n)))) :
    MemLp G pe ((volume.restrict (K : Set (𝔼 n))).restrict S') ∧
    eLpNorm G pe ((volume.restrict (K : Set (𝔼 n))).restrict S') ≤
      eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) pe (volume.restrict (K : Set (𝔼 n))) := by
  have hae : G =ᵐ[(volume.restrict (K : Set (𝔼 n))).restrict S'] (v.val.snd : 𝔼 n → 𝔼 n) := by
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem hS'] with x hx hxS
    rw [hx, hη1 x hxS, hdη1 x hxS, one_smul, smul_zero, add_zero]
  have hle : eLpNorm G pe ((volume.restrict (K : Set (𝔼 n))).restrict S') ≤
      eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) pe (volume.restrict (K : Set (𝔼 n))) := by
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact ⟨hle.trans_lt hvm, hle⟩

/-- A boundary integral over `Γ ⊆ ∂K` is the `∂K` integral of the indicator. -/
theorem section2_matrix_holder_boundary_integral {n : ℕ} (K : 𝒪 n) {Γ : Set (𝔼 n)}
    (hΓm : MeasurableSet Γ) (hΓ : Γ ⊆ frontier (K : Set (𝔼 n))) (f : 𝔼 n → ℝ) :
    ∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict Γ =
      ∫ x, Γ.indicator f x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (K : Set (𝔼 n))) := by
  rw [integral_indicator hΓm, Measure.restrict_restrict hΓm, Set.inter_eq_left.2 hΓ]

/-- The boundary datum `1_Γ ηq` is in `L^∞(∂K)` with norm `≤ Kq`. -/
theorem section2_matrix_holder_boundary_datum {n : ℕ} (K : 𝒪 n) {Γ : Set (𝔼 n)}
    (hΓm : MeasurableSet Γ) (hΓ : Γ ⊆ frontier (K : Set (𝔼 n))) (η q : 𝔼 n → ℝ) {Kq : ℝ}
    (hηc : Continuous η) (hη : ∀ x, |η x| ≤ 1)
    (hq : AEStronglyMeasurable q
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict Γ))
    (hqK : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict Γ,
      |q x| ≤ Kq) (hKq : 0 ≤ Kq) :
    MemLp (Γ.indicator fun x => η x * q x) ∞
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n)))) ∧
      eLpNorm (Γ.indicator fun x => η x * q x) ∞
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n)))) ≤ ENNReal.ofReal Kq := by
  set σK := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (K : Set (𝔼 n))) with hσK
  have hres : σK.restrict Γ =
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict Γ := by
    rw [hσK, Measure.restrict_restrict hΓm, Set.inter_eq_left.2 hΓ]
  have hm : AEStronglyMeasurable (Γ.indicator fun x => η x * q x) σK := by
    rw [aestronglyMeasurable_indicator_iff hΓm, hres]
    exact hηc.aestronglyMeasurable.mul hq
  have hb : ∀ᵐ x ∂σK, ‖Γ.indicator (fun x => η x * q x) x‖ ≤ Kq := by
    have h0 : ∀ᵐ x ∂σK.restrict Γ, |q x| ≤ Kq := by rw [hres]; exact hqK
    rw [ae_restrict_iff' hΓm] at h0
    filter_upwards [h0] with x hx
    by_cases hxΓ : x ∈ Γ
    · rw [Set.indicator_of_mem hxΓ, Real.norm_eq_abs, abs_mul]
      calc |η x| * |q x| ≤ 1 * Kq := mul_le_mul (hη x) (hx hxΓ) (abs_nonneg _) zero_le_one
        _ = Kq := one_mul _
    · simp only [hxΓ, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      exact hKq
  have hle : eLpNorm (Γ.indicator fun x => η x * q x) ∞ σK ≤ ENNReal.ofReal Kq := by
    have h := eLpNorm_le_of_ae_bound (p := ∞) hm hb
    simpa using h
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

end PaperFormalization.Internal

end
