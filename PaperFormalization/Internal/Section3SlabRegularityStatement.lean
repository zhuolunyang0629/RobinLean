module

public import PaperFormalization.Internal.Section3Dong27Statement
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3AverageL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Slab regularity (Section 3, statement)

`section3_slab_regularity_statement` is the slab regularity statement of Section 3, with the
hypothesis `D ≠ ⊤`. The Dong proposition enters as the first premise. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Slab regularity: a weak solution of the Neumann-form equation on the thin slab
`{‖z'‖ < 2, |z_n| < r}` (tests need not vanish on the faces) has a C¹ representative whose
gradient satisfies a uniform sup + β-Hölder bound on `{‖z'‖ < 1, |z_n| < r}`. -/
@[expose] def section3_slab_regularity_statement : Prop :=
  section3_dong27_laminate_statement →
  ∀ (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (ν K R : ℝ), 0 < ν → 0 < K → 0 < R →
  ∃ N : ℝ, 0 < N ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (r : ℝ), 0 < r → r ≤ R / 2 →
  let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
  let P₁ : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 1 ∧ |(Q z).snd| < r}
  ∀ (Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = P →
  ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c f : EuclideanSpace ℝ (Fin n) → ℝ) (D : ℝ≥0∞),
    D ≠ ⊤ →
    Sobolev.has_weak_gradient_on Pₒ w Dw →
    MemLp w 2 (volume.restrict P) → MemLp Dw 2 (volume.restrict P) →
    ContinuousOn A P → ContinuousOn B P → ContinuousOn F P →
    AEStronglyMeasurable b (volume.restrict P) →
    AEStronglyMeasurable c (volume.restrict P) →
    AEStronglyMeasurable f (volume.restrict P) →
    (∀ z ∈ P, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) →
    (∀ z ∈ P, ‖B z‖ ≤ K ∧ ‖b z‖ ≤ K ∧ |c z| ≤ K) →
    (∀ z ∈ P, ∀ y ∈ P, ‖A z - A y‖ ≤ K * ‖z - y‖ ∧ ‖B z - B y‖ ≤ K * ‖z - y‖) →
    (∀ z ∈ P, ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal K * D ∧
      ENNReal.ofReal |f z| ≤ ENNReal.ofReal K * D) →
    (∀ z ∈ P, ∀ y ∈ P, z ≠ y →
      ENNReal.ofReal (‖F z - F y‖ / dist z y ^ (β : ℝ)) ≤ ENNReal.ofReal K * D) →
    (∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
      ∫ z in P, (fderiv ℝ ζ z) (A z (Dw z) + w z • B z - F z) =
        ∫ z in P, (inner ℝ (b z) (Dw z) + c z * w z - f z) * ζ z) →
    ∃ wt : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 wt P ∧
      wt =ᵐ[volume.restrict P] w ∧
      (fun z => gradient wt z) =ᵐ[volume.restrict P] Dw ∧
      section3SupNorm P₁ (fderiv ℝ wt) + section3HolderSeminorm β P₁ (fderiv ℝ wt) ≤
        ENNReal.ofReal N * (D + section3AverageL2 P w)

end PaperFormalization.Internal

end
