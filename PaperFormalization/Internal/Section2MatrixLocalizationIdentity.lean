module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2MatrixLocalizationBasic
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, matrix Hölder estimate: the `W`-side identity obtained by testing with `ηψ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The test `ηψ` vanishes outside `B̄(x₀,ρ)` when `tsupport η ⊆ B(x₀,ρ)`. -/
theorem section2_matrix_localization_wvan {n : ℕ} {W : 𝒪 n} {x₀ : 𝔼 n} {ρ : ℝ}
    {η ψ f : 𝔼 n → ℝ} (hηs : tsupport η ⊆ Metric.ball x₀ ρ)
    (hw : f =ᵐ[volume.restrict (W : Set (𝔼 n))] fun x => η x * ψ x) :
    f =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ ρ)] 0 := by
  have h1 := (ae_restrict_iff' W.isOpen.measurableSet).mp hw
  refine (ae_restrict_iff' (W.isOpen.measurableSet.diff
    Metric.isClosed_closedBall.measurableSet)).mpr ?_
  filter_upwards [h1] with x hx hxs
  have hxt : x ∉ tsupport η := fun h => hxs.2 (Metric.ball_subset_closedBall (hηs h))
  have h2 : f x = η x * ψ x := hx hxs.1
  rw [h2, Pi.zero_apply, image_eq_zero_of_notMem_tsupport hxt, zero_mul]

/-- The boundary pairing of the test `ηψ` against `q` on a piece `S ⊆ ∂W`. -/
theorem section2_matrix_localization_trace_rhs {n : ℕ} (hn : 2 ≤ n) {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {S : Set (𝔼 n)} (hS : S ⊆ frontier (W : Set (𝔼 n))) {η ψ : 𝔼 n → ℝ} (q : 𝔼 n → ℝ)
    (hηψ : ContDiff ℝ ∞ (fun x => η x * ψ x)) (hηψc : HasCompactSupport (fun x => η x * ψ x))
    (w : ↥(Sobolev.h1_subspace W))
    (hw : (w.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (W : Set (𝔼 n))] fun x => η x * ψ x) :
    (∫ x, q x * (Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S) =
      ∫ x, (η x * q x) * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S := by
  have hT := Section2Adequacy.boundary_trace_has_characterization n hn W hWb hWL
    (fun x => η x * ψ x) hηψ hηψc w hw
  have hTS := hT.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
  refine integral_congr_ae ?_
  filter_upwards [hTS] with x hx
  have hx' : (Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x = η x * ψ x := hx
  rw [hx']
  ring

/-- The pointwise form of the localisation identity, given `∇w = ∇(ηψ)` a.e. -/
theorem section2_matrix_localization_hpt {n : ℕ} {μ : Measure (𝔼 n)} {η ψ a : 𝔼 n → ℝ}
    {Gu Gw : 𝔼 n → 𝔼 n} (hη : Differentiable ℝ η) (hψ : Differentiable ℝ ψ)
    (hw : Gw =ᵐ[μ] gradient (fun x => η x * ψ x)) :
    (fun x => inner ℝ (η x • Gu x + a x • gradient η x) (gradient ψ x)) =ᵐ[μ]
      fun x => inner ℝ (Gu x) (Gw x) - inner ℝ (Gu x) (gradient η x) * ψ x +
        inner ℝ (a x • gradient η x) (gradient ψ x) := by
  filter_upwards [hw] with x hx
  have hx' : Gw x = gradient (fun y => η y * ψ y) x := hx
  rw [hx', section2_matrix_localization_gradient_mul (hη x) (hψ x)]
  exact section2_matrix_localization_pt _ _ _ _ _ _

/-- Integrability of the two lower-order terms of the localisation identity. -/
theorem section2_matrix_localization_integrable {n : ℕ} {μ : Measure (𝔼 n)} [IsFiniteMeasure μ]
    {η ψ : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hψ : ContDiff ℝ ∞ ψ)
    {G : 𝔼 n → 𝔼 n} (hG : MemLp G 2 μ) {a : 𝔼 n → ℝ} (ha : MemLp a 2 μ) :
    Integrable (fun x => inner ℝ (G x) (gradient η x) * ψ x) μ ∧
      Integrable (fun x => inner ℝ (a x • gradient η x) (gradient ψ x)) μ := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hgη : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp (hη1.continuous_fderiv one_ne_zero)
  have hgψ : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp (hψ1.continuous_fderiv one_ne_zero)
  have hgηc : HasCompactSupport (gradient η) :=
    (hηc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (𝔼 n)).symm)
  obtain ⟨M2, hM2⟩ := section2_matrix_localization_bdd hgη.norm hψ.continuous.norm hgηc.norm
  obtain ⟨M3, hM3⟩ := section2_matrix_localization_bdd hgη.norm hgψ.norm hgηc.norm
  exact ⟨section2_matrix_localization_int_a hG hgη hψ.continuous hM2,
    section2_matrix_localization_int_b ha hgη hgψ hM3⟩

/-- Integral bookkeeping of the localisation identity (generic integrands). -/
theorem section2_matrix_localization_integral_split {n : ℕ} {μ : Measure (𝔼 n)}
    {L P Q R : 𝔼 n → ℝ} (hP : Integrable P μ) (hQ : Integrable Q μ) (hR : Integrable R μ)
    (hpt : L =ᵐ[μ] fun x => P x - Q x + R x) {B : ℝ} (hPB : ∫ x, P x ∂μ = B) :
    ∫ x, L x ∂μ = (∫ x, R x ∂μ) - (∫ x, Q x ∂μ) + B := by
  have hPQ : Integrable (fun x => P x - Q x) μ := hP.sub hQ
  rw [integral_congr_ae hpt, integral_add hPQ hR, integral_sub hP hQ, hPB]
  ring

/-- The `W`-side identity: testing with `ηψ` (an admissible `H¹(W)` test with trace `ηψ`). -/
theorem section2_matrix_localization_identity {n : ℕ} (hn : 2 ≤ n) {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {x₀ : 𝔼 n} {r : ℝ} {D : Set (𝔼 n)}
    (hfront : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (W : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier D ∩ Metric.ball x₀ (4 * r)))
    {η : 𝔼 n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball x₀ (3 * r)) {ψ : 𝔼 n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, inner ℝ (η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x)
        (gradient ψ x) ∂volume.restrict (W : Set (𝔼 n))) =
      (∫ x, inner ℝ ((u.val.fst : 𝔼 n → ℝ) x • gradient η x) (gradient ψ x)
          ∂volume.restrict (W : Set (𝔼 n))) -
        (∫ x, inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x) * ψ x
          ∂volume.restrict (W : Set (𝔼 n))) +
        ∫ x, (η x * q x) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier D ∩ Metric.ball x₀ (4 * r)) := by
  have hfin : IsFiniteMeasure (volume.restrict (W : Set (𝔼 n))) :=
    isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hηψ : ContDiff ℝ ∞ (fun x => η x * ψ x) := hη.mul hψ
  have hηψc : HasCompactSupport (fun x => η x * ψ x) := hηc.mul_right (f' := ψ)
  obtain ⟨w, hw1, hw2⟩ := Section2Adequacy.test_in_h1 W hηψ hηψc
  have hwid := hid w (section2_matrix_localization_wvan hηs hw1)
  have hRHS := section2_matrix_localization_trace_rhs hn hWb hWL hfront q hηψ hηψc w hw1
  obtain ⟨hF2, hF3⟩ := section2_matrix_localization_integrable hη hηc hψ
    (Lp.memLp u.val.snd) (Lp.memLp u.val.fst)
  have hF1 : Integrable (fun x => inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) ((w.val.snd : 𝔼 n → 𝔼 n) x))
      (volume.restrict (W : Set (𝔼 n))) := L2.integrable_inner (𝕜 := ℝ) u.val.snd w.val.snd
  have hpt := section2_matrix_localization_hpt (Gu := (u.val.snd : 𝔼 n → 𝔼 n))
    (a := (u.val.fst : 𝔼 n → ℝ)) (hη.differentiable (by simp)) (hψ.differentiable (by simp)) hw2
  exact section2_matrix_localization_integral_split hF1 hF2 hF3 hpt (hwid.trans hRHS)

end PaperFormalization.Internal

end
