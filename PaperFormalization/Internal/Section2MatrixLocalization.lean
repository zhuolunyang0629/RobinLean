module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2MatrixLocalizationBasic
import PaperFormalization.Internal.Section2MatrixLocalizationExtend
import PaperFormalization.Internal.Section2MatrixLocalizationIdentity
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, matrix Hölder estimate: localisation onto a collar shape (`section2_matrix_localization_statement`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Localisation onto a collar shape (`section2_matrix_localization_statement`). -/
theorem section2_matrix_localization :
  ∀ (n : ℕ) (hn : 2 ≤ n) (W K : 𝒪 n) (hWb : Bornology.IsBounded (W : Set (𝔼 n)))
    (hWL : Geometry.has_lipschitz_boundary W) (x₀ : 𝔼 n) (r : ℝ) (D : Set (𝔼 n)),
  0 < r →
  (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D →
  Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)) →
  Disjoint (K : Set (𝔼 n)) (closure D) →
  frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n)) →
  let σD := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier D ∩ Metric.ball x₀ (4 * r))
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ),
  AEStronglyMeasurable q σD → (∃ Kq : ℝ, ∀ᵐ x ∂σD, |q x| ≤ Kq) →
  (∀ v : ↥(Sobolev.h1_subspace W),
    (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
    (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
      ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x ∂σD) →
  ∀ η : 𝔼 n → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Metric.ball x₀ (3 * r) →
  ∃ v : ↥(Sobolev.h1_subspace K),
    (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (K : Set (𝔼 n))]
      (fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) ∧
    (v.val.snd : 𝔼 n → 𝔼 n) =ᵐ[volume.restrict (K : Set (𝔼 n))]
      (fun x => η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x) ∧
    ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
        (∫ x, inner ℝ ((u.val.fst : 𝔼 n → ℝ) x • gradient η x) (gradient ψ x)
            ∂volume.restrict (K : Set (𝔼 n))) -
        (∫ x, inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x) * ψ x ∂volume.restrict (K : Set (𝔼 n))) +
        ∫ x, (η x * q x) * ψ x ∂σD := by
  intro n hn W K hWb hWL x₀ r D hr hWB hBK hKD hDK σD u q _hqm _hqb hid η hη hηs
  have hηc : HasCompactSupport η := IsCompact.of_isClosed_subset (isCompact_closedBall x₀ (3 * r))
    (isClosed_tsupport η) (hηs.trans Metric.ball_subset_closedBall)
  have hS4 : tsupport η ⊆ Metric.ball x₀ (4 * r) :=
    hηs.trans (Metric.ball_subset_ball (by linarith))
  have hKS : (K : Set (𝔼 n)) ∩ tsupport η ⊆ W := fun x hx =>
    section2_matrix_localization_K_sub hWB hKD ⟨hx.1, hS4 hx.2⟩
  have hWS : (W : Set (𝔼 n)) ∩ tsupport η ⊆ K := fun x hx =>
    section2_matrix_localization_W_sub hWB hBK ⟨hx.1, hS4 hx.2⟩
  have hfront := section2_matrix_localization_frontier hWB hKD hDK
  have hzero : ∀ x, x ∉ tsupport η → η x = 0 ∧ gradient η x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, Section2Adequacy.gradient_zero_of_not_mem_tsupport hx⟩
  obtain ⟨v, hv1, hv2⟩ := section2_matrix_localization_extend u hη hηc hKS
  refine ⟨v, hv1, hv2, fun ψ hψ => ?_⟩
  have hL1 : (∫ x, inner ℝ (v.val.snd x) (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n))) =
      ∫ x, inner ℝ (η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x)
        (gradient ψ x) ∂volume.restrict (K : Set (𝔼 n)) :=
    integral_congr_ae (by filter_upwards [hv2] with x hx; rw [hx])
  have hL2 := section2_matrix_localization_transfer hKS hWS
    (fun x => inner ℝ (η x • (u.val.snd : 𝔼 n → 𝔼 n) x + (u.val.fst : 𝔼 n → ℝ) x • gradient η x)
      (gradient ψ x)) (fun x hx => by
        simp only [(hzero x hx).1, (hzero x hx).2, zero_smul, smul_zero, add_zero, inner_zero_left])
  have hT1 := section2_matrix_localization_transfer hKS hWS
    (fun x => inner ℝ ((u.val.fst : 𝔼 n → ℝ) x • gradient η x) (gradient ψ x)) (fun x hx => by
        simp only [(hzero x hx).2, smul_zero, inner_zero_left])
  have hT2 := section2_matrix_localization_transfer hKS hWS
    (fun x => inner ℝ ((u.val.snd : 𝔼 n → 𝔼 n) x) (gradient η x) * ψ x) (fun x hx => by
        simp only [(hzero x hx).2, inner_zero_right, zero_mul])
  rw [hL1, hL2, hT1, hT2]
  exact section2_matrix_localization_identity hn hWb hWL hfront u q hid hη hηc hηs hψ

end PaperFormalization.Internal

end
