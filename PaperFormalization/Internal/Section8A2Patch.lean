module

public import PaperFormalization.Internal.Section8A2Global
public import PaperFormalization.Internal.Section5UHVerticalPatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 8, the vertical bound: patch bounds from the variable first estimate

Copy of `section5_vd_patch` with the constant Theorem 3.1 replaced by the variable Theorem 3.1 hypothesis (through
`section8_a2v_global_representative`): on every legal patch `r(ξ)‖∇V‖ ≤ A K` and `∇V` is `θ`-Hölder, with
`A = C₁ (3 + 2R)` depending only on `(n, θ, γ₀, Λ, R, c₁, c₂)`. With `gᵢ(0) = 0` the Robin-weighted centre `cΓ`
vanishes, so the γ-free patch arithmetic `section5_vd_patch_bounds` applies verbatim. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- Patch bounds for the variable local solution. -/
theorem section8_a2v_patch (hT31 : s8_local_estimates_statement) (hD : section3_dong27_laminate_statement)
    (n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0)
    (hθ : 0 < θ) (hθ1 : θ < 1) (γ₀ Λ R c₁ c₂ : ℝ) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
    ∀ (a : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    Section3.section3_graph_geometry R c₁ c₂ h →
    ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
    ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
      (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
    s8FaceBonding R γ₀ Λ Γ →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
    ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
    V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
    (∀ i, g i 0 = 0) →
    (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
    ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), ‖ξ‖ < R / 2 →
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ →
        section3Scale ε ξ * ‖fderiv ℝ V x‖ ≤ A * K) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
        ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ → ‖(Q (y - a)).fst - ξ‖ < section3Scale ε ξ →
        ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤
          A * K / section3Scale ε ξ ^ (1 + (θ : ℝ)) * ‖x - y‖ ^ (θ : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, -, hA1γ⟩ := section8_a2v_global_representative hT31 hD n hn θ hθ hθ1 γ₀ Λ R c₁ c₂
    hγ₀ hR hc₁ hc₂
  refine ⟨C₁ * (3 + 2 * R), by positivity, ?_⟩
  intro ε hε hεR hεR2 a Q h hg W hb hl hW Γ g u V K hK hΓ hsol hV hVu hVK hg0 hgK ξ hξ
  have hr : 0 < section3Scale ε ξ := by
    rw [section3Scale]
    have : 0 < ε + ‖ξ‖ ^ 2 := by positivity
    positivity
  have hξR : ‖ξ‖ < R := by linarith
  have hgap : -ε / 2 + h 1 ξ < ε / 2 + h 0 ξ := by
    have h1 := hg.2.1 ξ (mem_ball_zero_iff.mpr hξR)
    nlinarith [sq_nonneg ‖ξ‖]
  obtain ⟨x₀, hξx₀, hmx₀⟩ : ∃ x₀ : EuclideanSpace ℝ (Fin n), (Q (x₀ - a)).fst = ξ ∧
      (Q (x₀ - a)).snd = ((-ε / 2 + h 1 ξ) + (ε / 2 + h 0 ξ)) / 2 := by
    refine ⟨a + Q.symm (WithLp.toLp 2 (ξ, ((-ε / 2 + h 1 ξ) + (ε / 2 + h 0 ξ)) / 2)), ?_, ?_⟩ <;>
      rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply] <;> rfl
  have hx₀W : x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · rw [hξx₀]; exact hξR
    · rw [hξx₀, hmx₀]; linarith
    · rw [hξx₀, hmx₀]; linarith
    · rw [hξx₀, sub_zero]; exact hξR
  have hx₀c : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2) := by
    refine ⟨hx₀W, ?_, ?_, ?_, ?_⟩
    · rw [hξx₀]; exact hξR
    · rw [hξx₀, hmx₀]; linarith
    · rw [hξx₀, hmx₀]; linarith
    · rw [hξx₀, sub_zero]; exact hξ
  have hgH : ∀ i, section3HolderNorm θ (Metric.ball 0 R) (g i) < (⊤ : ℝ≥0∞) :=
    fun i => lt_of_le_of_lt (hgK i) ENNReal.ofReal_lt_top
  have hlegal : ‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst ≤ R := by
    rw [hξx₀]
    exact (section5_legal_small_gap_scale _ R ε ξ hR hε hεR2 hξ.le).le
  have key1 := (hA1γ ε hε hεR a Q h hg W hb hl hW Γ g u V hΓ hgH hsol hV hVu x₀ hx₀c hlegal).1
  clear hA1γ
  rw [hξx₀] at key1
  have hcen : ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0) =
      (g 0 0 + g 1 0) / 2 := by
    rw [hg0 0, hg0 1]
    simp
  rw [hcen] at key1
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  have hN₂o : IsOpen (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ
      (2 * section3Scale ε ξ)) :=
    section5_sg_gapSet_isOpen W a Q ε R h hhc ξ (2 * section3Scale ε ξ)
  have hsub0 : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (2 * section3Scale ε ξ) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := fun x hx => hx.1
  have havg : section3AverageL2 (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ
      (2 * section3Scale ε ξ)) (fun x => u.val.fst x - (g 0 0 + g 1 0) / 2) ≤ ENNReal.ofReal K := by
    have hum : AEStronglyMeasurable (fun x => u.val.fst x - (g 0 0 + g 1 0) / 2)
        (volume.restrict (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ
          (2 * section3Scale ε ξ))) :=
      ((Lp.aestronglyMeasurable u.val.fst).mono_measure (Measure.restrict_mono hsub0 le_rfl)).sub
        aestronglyMeasurable_const
    apply section5_vd_averageL2_le hK hum
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub0 hVu
    have h2 := ae_restrict_mem (μ := volume) hN₂o.measurableSet
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hg0 0, hg0 1, ← hx1]
    simpa using hVK x hx2.1
  have hG : section3HolderSeminorm θ (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 0) +
      section3HolderSeminorm θ (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 1) ≤
      ENNReal.ofReal (2 * K) := by
    have hi : ∀ i, section3HolderSeminorm θ (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g i) ≤
        ENNReal.ofReal K := fun i =>
      section5_vd_holderSeminorm_mono θ (S := section3DatumPatch R ξ (4 * section3Scale ε ξ))
        (T := Metric.ball 0 R) (fun x hx => hx.1) (g i) K hK (le_trans le_add_self (hgK i))
    calc _ ≤ ENNReal.ofReal K + ENNReal.ofReal K := add_le_add (hi 0) (hi 1)
      _ = ENNReal.ofReal (2 * K) := by rw [← ENNReal.ofReal_add hK hK]; ring_nf
  have hlegal' := section5_legal_small_gap_scale _ R ε ξ hR hε hεR2 hξ.le
  have hrR : section3Scale ε ξ ≤ R := by have := norm_nonneg ξ; linarith
  obtain ⟨hb1, hb2⟩ := section5_vd_patch_bounds hr hθ1 hC₁ hK hR hrR havg hg0 hG key1
  have hxN : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - ξ‖ < section3Scale ε ξ →
      x ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (section3Scale ε ξ) := by
    intro x hxW hxr
    have hx := hxW
    rw [hW] at hx
    exact ⟨hxW, hx.2.1, hx.2.2.1, hx.2.2.2.1, hxr⟩
  exact ⟨fun x hxW hxr => hb1 x (hxN x hxW hxr),
    fun x hxW y hyW hxr hyr => hb2 x (hxN x hxW hxr) y (hxN y hyW hyr)⟩

end PaperFormalization.Internal

end
