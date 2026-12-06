module

public import PaperFormalization.Internal.Section2MatrixHolderStep
public import PaperFormalization.Frozen.Section2BoundaryTrace
import PaperFormalization.Internal.Section2MatrixLocalization
import PaperFormalization.Internal.Section2MatrixCaccioppoli
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! # Matrix Hölder estimate (GT 8.36 route): the exponent step on the original domain `W`

The localisation step localises `u` with a cutoff `η` (= 1 on `B(x₀,ρ')`, supported in `B(x₀,ρ)`) onto the collar shape `K`;
the one-step lemma `section2_matrix_holder_step` then upgrades `∇u ∈ L^{p₀}(W ∩ B(x₀,ρ))` to
`∇u ∈ L^p(W ∩ B(x₀,ρ'))`, `pn/(p+n) ≤ p₀`, and gives `∇(ηu) ∈ L^p(K)`, with explicit bounds. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- On `B(x₀,ρ)`, `ρ ≤ 4r`, the collar `K` and the domain `W` coincide. -/
theorem section2_matrix_holder_inter_eq {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {r ρ : ℝ}
    {D : Set (𝔼 n)} (hρ : ρ ≤ 4 * r)
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D)) :
    Metric.ball x₀ ρ ∩ (K : Set (𝔼 n)) = (W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ := by
  have hsub : Metric.ball x₀ ρ ⊆ Metric.ball x₀ (4 * r) := Metric.ball_subset_ball hρ
  ext y
  constructor
  · rintro ⟨hyb, hyK⟩
    have hy : y ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) := by
      rw [hWD]
      exact ⟨hsub hyb, fun hyD => Set.disjoint_left.1 hKD hyK hyD⟩
    exact ⟨hy.1, hyb⟩
  · rintro ⟨hyW, hyb⟩
    have hy : y ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) := ⟨hyW, hsub hyb⟩
    rw [hWD] at hy
    exact ⟨hyb, hDK hy⟩

/-- The `∂D ∩ B(x₀,4r)` boundary term of the localisation step as a `∂K` term with the indicator datum. -/
theorem section2_matrix_holder_identity_convert {n : ℕ} {K : 𝒪 n} {Γ : Set (𝔼 n)}
    (hΓm : MeasurableSet Γ) (hΓ : Γ ⊆ frontier (K : Set (𝔼 n))) (v : ↥(Sobolev.h1_subspace K))
    (a η q : 𝔼 n → ℝ) (G : 𝔼 n → 𝔼 n)
    (hv3 : ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        (∫ x, inner ℝ (a x • gradient η x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) -
        (∫ x, inner ℝ (G x) (gradient η x) * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
        ∫ x, (η x * q x) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict Γ) :
    ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        (∫ x, inner ℝ (a x • gradient η x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) -
        (∫ x, inner ℝ (G x) (gradient η x) * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
        ∫ x, Γ.indicator (fun x => η x * q x) x * ψ x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier (K : Set (𝔼 n))) := by
  intro ψ hψ
  have e : (∫ x, Γ.indicator (fun x => η x * q x * ψ x) x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (K : Set (𝔼 n)))) =
      ∫ x, Γ.indicator (fun x => η x * q x) x * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      Set.indicator_mul_left Γ (fun x => η x * q x) ψ)
  rw [hv3 ψ hψ, section2_matrix_holder_boundary_integral K hΓm hΓ, e]

theorem section2_matrix_holder_local_mxb {n : ℕ} (hn : 2 ≤ n) {W K : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {x₀ : 𝔼 n} {r : ℝ} (hr : 0 < r) {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hfr : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) {Ku Kq : ℝ} (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq)
    (hu : eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku)
    (hqm : AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r))))
    (hqK : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier D ∩ Metric.ball x₀ (4 * r)))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hηs : tsupport η ⊆ Metric.ball x₀ (3 * r)) :
    ∃ v : ↥(Sobolev.h1_subspace K),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (K : Set (𝔼 n))]
        (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) ∧
      (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (K : Set (𝔼 n))]
        (fun x => η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x) ∧
      MemLp ((frontier D ∩ Metric.ball x₀ (4 * r)).indicator fun x => η x * q x) ∞
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n)))) ∧
      eLpNorm ((frontier D ∩ Metric.ball x₀ (4 * r)).indicator fun x => η x * q x) ∞
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (K : Set (𝔼 n)))) ≤ ENNReal.ofReal Kq ∧
      ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
        (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
          (∫ x, inner ℝ ((u.val.fst : 𝔼 n → ℝ) x • gradient η x) (gradient ψ x)
            ∂volume.restrict (K : Set (𝔼 n))) -
          (∫ x, inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x) * ψ x
            ∂volume.restrict (K : Set (𝔼 n))) +
          ∫ x, (frontier D ∩ Metric.ball x₀ (4 * r)).indicator (fun x => η x * q x) x * ψ x
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
              (frontier (K : Set (𝔼 n))) := by
  have hΓm : MeasurableSet (frontier D ∩ Metric.ball x₀ (4 * r)) :=
    isClosed_frontier.measurableSet.inter measurableSet_ball
  obtain ⟨v, hv1, hv2, hv3⟩ := section2_matrix_localization n hn W K hWb hWL x₀ r D hr hWD hDK hKD
    hfr u q hqm ⟨Kq, hqK⟩ hid η hη hηs
  have hη1' : ∀ y, |η y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  obtain ⟨hℓ, hℓK⟩ := section2_matrix_holder_boundary_datum K hΓm hfr η q hη.continuous hη1' hqm
    hqK hKq
  exact ⟨v, hv1, hv2, hℓ, hℓK, section2_matrix_holder_identity_convert hΓm hfr v _ η q _ hv3⟩

/-- The exponent step on `W` (localisation + one-step lemma + restriction). -/
theorem section2_matrix_holder_local_step {n : ℕ} (hn : 2 ≤ n) {W K : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {x₀ : 𝔼 n} {r : ℝ} (hr : 0 < r) {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hfr : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) {Ku Kq : ℝ} (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq)
    (hu : eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku)
    (hqm : AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r))))
    (hqK : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier D ∩ Metric.ball x₀ (4 * r)))
    {p N : ℝ} (hN : section2_matrix_e1_grad_bound n p K N)
    {p₀ : ℝ} (hs0 : 0 < p * n / (p + n)) (hp₀ : p * n / (p + n) ≤ p₀)
    {η : 𝔼 n → ℝ} {L ρ ρ' : ℝ} (hη : ContDiff ℝ ∞ η) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hηs : tsupport η ⊆ Metric.ball x₀ ρ) (hρ : ρ ≤ 3 * r) (hρ' : ρ' ≤ ρ)
    (hη1 : ∀ y ∈ Metric.ball x₀ ρ', η y = 1) (hdη1 : ∀ y ∈ Metric.ball x₀ ρ', gradient η y = 0)
    (hdη0 : ∀ y, y ∉ Metric.ball x₀ ρ → gradient η y = 0) (hdη : ∀ y, ‖gradient η y‖ ≤ L)
    (hdηc : Continuous (gradient η))
    (hG : MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ))) :
    ∃ v : ↥(Sobolev.h1_subspace K),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (K : Set (𝔼 n))]
        (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) ∧
      MemLp (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
      MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p)
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ')) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p)
          (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ')) ≤
        eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ∧
      eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))) ≤
        ENNReal.ofReal N * (volume (Metric.ball x₀ ρ) ^ (ENNReal.ofReal p).toReal⁻¹ *
            ENNReal.ofReal (Ku * L) +
          ENNReal.ofReal L * (eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
              (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) *
            volume (Metric.ball x₀ ρ) ^
              (1 / (ENNReal.ofReal (p * n / (p + n))).toReal - 1 / (ENNReal.ofReal p₀).toReal)) +
          ENNReal.ofReal Kq) := by
  have hρ4 : ρ ≤ 4 * r := by linarith
  obtain ⟨v, hv1, hv2, hℓ, hℓK, hid'⟩ := section2_matrix_holder_local_mxb hn hWb hWL hr hWD hDK hKD
    hfr u q hKu hKq hu hqm hqK hid hη hη01 (hηs.trans (Metric.ball_subset_ball hρ))
  have hrestr : ∀ s, s ≤ 4 * r → (volume.restrict (K : Set (𝔼 n))).restrict (Metric.ball x₀ s) =
      volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ s) := by
    intro s hs
    rw [Measure.restrict_restrict measurableSet_ball,
      section2_matrix_holder_inter_eq hs hWD hDK hKD]
  have ham : AEStronglyMeasurable (u.val.fst : 𝔼 n → ℝ) (volume.restrict (K : Set (𝔼 n))) :=
    (Lp.stronglyMeasurable u.val.fst).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (u.val.snd : 𝔼 n → 𝔼 n) (volume.restrict (K : Set (𝔼 n))) :=
    (Lp.stronglyMeasurable u.val.snd).aestronglyMeasurable
  have hess := section2_matrix_caccioppoli_ess (W := W) measurableSet_ball
    (Lp.stronglyMeasurable u.val.fst).aestronglyMeasurable hKu hu
  have ha : ∀ᵐ x ∂(volume.restrict (K : Set (𝔼 n))).restrict (Metric.ball x₀ ρ),
      |(u.val.fst : 𝔼 n → ℝ) x| ≤ Ku := by
    refine (congrArg (fun μ : Measure (𝔼 n) => ∀ᵐ x ∂μ, |(u.val.fst : 𝔼 n → ℝ) x| ≤ Ku)
      (hrestr ρ hρ4)).mpr ?_
    rw [ae_restrict_iff' (W.isOpen.measurableSet.inter measurableSet_ball)]
    rw [ae_restrict_iff' W.isOpen.measurableSet] at hess
    filter_upwards [hess] with x hx hxW
    exact hx hxW.1 (Metric.ball_subset_ball hρ4 hxW.2)
  have hG' : MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
      ((volume.restrict (K : Set (𝔼 n))).restrict (Metric.ball x₀ ρ)) :=
    (congrArg (fun μ : Measure (𝔼 n) => MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀) μ)
      (hrestr ρ hρ4)).mpr hG
  obtain ⟨hvm, hvb⟩ := section2_matrix_holder_step hN hs0 hp₀ measure_ball_lt_top v _ η _ _ ham hGm
    hdηc ha hdη hdη0 hG' hℓ hid'
  obtain ⟨hGr, hGrb⟩ := section2_matrix_holder_restrict_grad (pe := ENNReal.ofReal p) v
    (u.val.fst : 𝔼 n → ℝ) η (u.val.snd : 𝔼 n → 𝔼 n) measurableSet_ball hv2 hη1 hdη1 hvm
  have hKS : (volume.restrict (K : Set (𝔼 n))) (Metric.ball x₀ ρ) ≤ volume (Metric.ball x₀ ρ) :=
    Measure.restrict_apply_le _ _
  have hexp : 0 ≤ 1 / (ENNReal.ofReal (p * n / (p + n))).toReal - 1 / (ENNReal.ofReal p₀).toReal := by
    rw [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal (hs0.le.trans hp₀), sub_nonneg]
    exact one_div_le_one_div_of_le hs0 hp₀
  refine ⟨v, hv1, hvm, ?_, ?_, ?_⟩
  · exact (congrArg (fun μ : Measure (𝔼 n) => MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) μ)
      (hrestr ρ' (by linarith))).mp hGr
  · exact (congrArg (fun μ : Measure (𝔼 n) => eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) μ ≤
      eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p) (volume.restrict (K : Set (𝔼 n))))
      (hrestr ρ' (by linarith))).mp hGrb
  · have hEq : eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
        ((volume.restrict (K : Set (𝔼 n))).restrict (Metric.ball x₀ ρ)) =
        eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
          (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) :=
      congrArg (fun μ : Measure (𝔼 n) => eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀) μ)
        (hrestr ρ hρ4)
    have ha0 : 0 ≤ (ENNReal.ofReal p).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have h1 := mul_le_mul_left (ENNReal.rpow_le_rpow hKS ha0) (ENNReal.ofReal (Ku * L))
    have h2 := mul_le_mul_right (mul_le_mul' (le_of_eq hEq) (ENNReal.rpow_le_rpow hKS hexp))
      (ENNReal.ofReal L)
    exact hvb.trans (mul_le_mul_right (add_le_add (add_le_add h1 h2) hℓK) (ENNReal.ofReal N))

end PaperFormalization.Internal

end
