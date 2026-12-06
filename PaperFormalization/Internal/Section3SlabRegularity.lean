module

public import PaperFormalization.Internal.Section3SlabRegularityStatement
public import PaperFormalization.Internal.Section3SlabRegularityBound
public import PaperFormalization.Internal.Section3DongBall
public import PaperFormalization.Internal.Section3NormUtil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # `section3_slab_regularity`: C¹ representative and uniform gradient bounds on the slab -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabFinal

open PaperFormalization PaperFormalization.Section3

/-- Slab regularity without the Dong premise: from Dong on balls (`section3_dong_ball_statement`) and the Hölder patch estimate. -/
theorem section3_slab_regularity_core (hX1 : section3_dong_ball_statement)
    (hD0b : ∀ (d : ℕ) (F : Type) [NormedAddCommGroup F] (β : ℝ≥0), 0 < β → β ≤ 1 →
      ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
        (δ M K : ℝ), 0 < δ → 0 ≤ M → 0 ≤ K →
        (∀ x ∈ S, ‖f x‖ ≤ K) →
        (∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ)) →
        section3HolderSeminorm β S f ≤ ENNReal.ofReal (M + 2 * K * δ ^ (-(β : ℝ)))) :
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
          ENNReal.ofReal N * (D + section3AverageL2 P w) := by
  intro n hn β hβ0 hβ1 ν K R hν hK hR
  obtain ⟨N, hN, hB⟩ := section3_slab_bound hX1 hD0b hn hβ0 hβ1 hν hK hR
  refine ⟨N, hN, ?_⟩
  intro Q r hr hrR P P₁ Pₒ hPₒ w Dw A B b F c f D hDt hwg hwL hDL hAc hBc hFc hbm hcm hfm hAbd
    hBbd hlip hFbd hFhol heq
  have hbox : section3ReflBox Q 2 0 r = P := section3_refl_box_zero Q 2 r
  have hD0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  have hKD : ENNReal.ofReal K * D = ENNReal.ofReal (K * D.toReal) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hDt]
  have h : Section3SlabHyp Q β ν K r D.toReal Pₒ w Dw A B b F c f := by
    refine ⟨hPₒ.trans hbox.symm, hwg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbox]; exact hwL
    · rw [hbox]; exact hDL
    · rw [hbox]; exact hAc
    · rw [hbox]; exact hBc
    · rw [hbox]; exact hFc
    · rw [hbox]; exact hbm
    · rw [hbox]; exact hcm
    · rw [hbox]; exact hfm
    · rw [hbox]; exact hAbd
    · rw [hbox]; exact hBbd
    · rw [hbox]; exact hlip
    · rw [hbox]
      intro z hz
      obtain ⟨h1, h2⟩ := hFbd z hz
      rw [hKD] at h1 h2
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1,
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2⟩
    · rw [hbox]
      intro z hz y hy
      by_cases hzy : z = y
      · rw [hzy, sub_self, norm_zero]
        positivity
      · have h1 := hFhol z hz y hy hzy
        rw [hKD, ENNReal.ofReal_le_ofReal_iff (by positivity),
          div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hzy) _)] at h1
        exact h1
    · rw [hbox]; exact heq
  have hbox1 : section3ReflBox Q 1 0 r = P₁ := section3_refl_box_zero Q 1 r
  obtain ⟨wt, h1, h2, h3, h4⟩ := hB Q r hr hrR Pₒ w Dw A B b F c f D hDt h
  refine ⟨wt, ?_, ?_, ?_, ?_⟩
  · rw [← hbox]; exact h1
  · rw [← hbox]; exact h2
  · rw [← hbox]; exact h3
  · rw [← hbox, ← hbox1]; exact h4

/-- Slab regularity (`section3_slab_regularity_statement`), conditional on the Dong premise, which is
the first hypothesis of the statement itself. -/
theorem section3_slab_regularity : section3_slab_regularity_statement := fun hDong27 =>
  section3_slab_regularity_core (section3_dong_ball hDong27) section3_holder_patch

end SlabFinal

end PaperFormalization.Internal

end
