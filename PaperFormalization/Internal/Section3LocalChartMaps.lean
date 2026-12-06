module

public import PaperFormalization.Internal.Section3LocalChartBlock
public import PaperFormalization.Internal.Section4FlatteningTransport
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
import PaperFormalization.Internal.GapDomainBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: placement, chart, inverse and slab

The anisotropic placement `T`, the chart `Ψ = X ∘ T`, the inverse `T⁻¹ ∘ X⁻¹` and the
base slab; affine form, regularity and the slab-to-flattening-domain inclusion. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Maps

variable {n : ℕ}

/-- The anisotropic placement `T z = Q⁻¹(ξ + r z', (ε/r) zₙ)`. -/
noncomputable def section3LocalChartT
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    Section4FlatteningE n → Section4FlatteningE n := fun z =>
  Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))

/-- The inverse placement `y ↦ Q⁻¹(r⁻¹(y' - ξ), (r/ε) yₙ)`. -/
noncomputable def section3LocalChartTinv
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    Section4FlatteningE n → Section4FlatteningE n := fun y =>
  Q.symm (WithLp.toLp 2 (r⁻¹ • ((Q y).fst - ξ), (r / ε) * (Q y).snd))

/-- The local chart `Ψ = X ∘ T`. -/
noncomputable def section3LocalChartMap (ε : ℝ)
    (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) :
    Section4FlatteningE n → Section4FlatteningE n := fun z =>
  section4FlatteningMap ε (h 0) (h 1) a Q (section3LocalChartT Q ξ r ε z)

/-- The inverse chart `Ψ⁻¹ = T⁻¹ ∘ X⁻¹`. -/
noncomputable def section3LocalChartInv (ε : ℝ)
    (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) :
    Section4FlatteningE n → Section4FlatteningE n := fun x =>
  section3LocalChartTinv Q ξ r ε (section4FlatteningInv ε (h 0) (h 1) a Q x)

/-- The base slab `P ρ = {‖z'‖ < ρ, |zₙ| < r}`. -/
def section3LocalChartSlab
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (r ρ : ℝ) : Set (Section4FlatteningE n) :=
  {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < r}

variable (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))

theorem section3LocalChartT_chart (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ)
    (z : Section4FlatteningE n) :
    Q (section3LocalChartT Q ξ r ε z) =
      WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd) := by
  simp [section3LocalChartT]

theorem section3LocalChartTinv_chart (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ)
    (y : Section4FlatteningE n) :
    Q (section3LocalChartTinv Q ξ r ε y) =
      WithLp.toLp 2 (r⁻¹ • ((Q y).fst - ξ), (r / ε) * (Q y).snd) := by
  simp [section3LocalChartTinv]

theorem section3LocalChartT_Tinv {r ε : ℝ} (hr : r ≠ 0) (hε : ε ≠ 0)
    (ξ : Section4FlatteningE (n - 1)) (y : Section4FlatteningE n) :
    section3LocalChartT Q ξ r ε (section3LocalChartTinv Q ξ r ε y) = y := by
  apply section3LocalChart_eq_of_chart Q
  · rw [section3LocalChartT_chart, section3LocalChartTinv_chart]
    simp [smul_smul, hr]
  · rw [section3LocalChartT_chart, section3LocalChartTinv_chart]
    simp only [WithLp.toLp_snd]
    field_simp

theorem section3LocalChartTinv_T {r ε : ℝ} (hr : r ≠ 0) (hε : ε ≠ 0)
    (ξ : Section4FlatteningE (n - 1)) (z : Section4FlatteningE n) :
    section3LocalChartTinv Q ξ r ε (section3LocalChartT Q ξ r ε z) = z := by
  apply section3LocalChart_eq_of_chart Q
  · rw [section3LocalChartTinv_chart, section3LocalChartT_chart]
    simp [smul_smul, hr]
  · rw [section3LocalChartTinv_chart, section3LocalChartT_chart]
    simp only [WithLp.toLp_snd]
    field_simp

theorem section3LocalChartT_eq_affine (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    section3LocalChartT Q ξ r ε =
      fun z => Q.symm (WithLp.toLp 2 (ξ, 0)) + section3LocalChartDiag Q r (ε / r) z := by
  funext z
  apply section3LocalChart_eq_of_chart Q
  · rw [section3LocalChartT_chart, map_add, LinearIsometryEquiv.apply_symm_apply,
      section3LocalChartDiag_apply]
    simp
  · rw [section3LocalChartT_chart, map_add, LinearIsometryEquiv.apply_symm_apply,
      section3LocalChartDiag_apply]
    simp

theorem section3LocalChartTinv_eq_affine (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    section3LocalChartTinv Q ξ r ε =
      fun y => Q.symm (WithLp.toLp 2 (-(r⁻¹ • ξ), 0)) + section3LocalChartDiag Q r⁻¹ (r / ε) y := by
  funext y
  apply section3LocalChart_eq_of_chart Q
  · rw [section3LocalChartTinv_chart, map_add, LinearIsometryEquiv.apply_symm_apply,
      section3LocalChartDiag_apply]
    simp only [WithLp.add_fst, WithLp.toLp_fst]
    rw [smul_sub]
    abel
  · rw [section3LocalChartTinv_chart, map_add, LinearIsometryEquiv.apply_symm_apply,
      section3LocalChartDiag_apply]
    simp

theorem section3LocalChartT_contDiff (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    ContDiff ℝ 1 (section3LocalChartT Q ξ r ε) := by
  rw [section3LocalChartT_eq_affine]
  exact contDiff_const.add (section3LocalChartDiag Q r (ε / r)).contDiff

theorem section3LocalChartTinv_contDiff (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ) :
    ContDiff ℝ 1 (section3LocalChartTinv Q ξ r ε) := by
  rw [section3LocalChartTinv_eq_affine]
  exact contDiff_const.add (section3LocalChartDiag Q r⁻¹ (r / ε)).contDiff

theorem section3LocalChartT_hasFDerivAt (ξ : Section4FlatteningE (n - 1)) (r ε : ℝ)
    (z : Section4FlatteningE n) :
    HasFDerivAt (section3LocalChartT Q ξ r ε) (section3LocalChartDiag Q r (ε / r)) z := by
  rw [section3LocalChartT_eq_affine]
  exact (section3LocalChartDiag Q r (ε / r)).hasFDerivAt.const_add _

theorem section3LocalChartT_mem {R r ε ρ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {ξ : Section4FlatteningE (n - 1)}
    (hball : Metric.ball ξ (ρ * r) ⊆ Metric.ball 0 R) {z : Section4FlatteningE n}
    (hz : z ∈ section3LocalChartSlab Q r ρ) :
    section3LocalChartT Q ξ r ε z ∈ section4FlatteningY Q ε R ∧
      ‖(Q (section3LocalChartT Q ξ r ε z)).fst - ξ‖ < ρ * r := by
  obtain ⟨hz1, hz2⟩ := hz
  have hT := section3LocalChartT_chart Q ξ r ε z
  have hdist : ‖ξ + r • (Q z).fst - ξ‖ < ρ * r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hmem : ξ + r • (Q z).fst ∈ Metric.ball 0 R :=
    hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hdist)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hT]
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  · rw [hT]
    simp only [WithLp.toLp_snd]
    rw [abs_mul, abs_of_pos (div_pos hε hr)]
    calc ε / r * |(Q z).snd| < ε / r * r := mul_lt_mul_of_pos_left hz2 (div_pos hε hr)
      _ = ε := by field_simp
  · rw [hT]
    simpa using hdist

end Maps

section Gap

theorem section3LocalChart_pair_eq {d : ℕ} (h : Fin 2 → Section4FlatteningE d → ℝ) :
    section4FlatteningPair (h 0) (h 1) = h := by
  funext i
  fin_cases i <;> simp [section4FlatteningPair]

variable {n : ℕ}

theorem section3LocalChart_gap_subset (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ε R : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (ξ : Section4FlatteningE (n - 1)) (s : ℝ) :
    section3GapSet Set.univ a Q ε R h ξ s ⊆ section4FlatteningW a Q ε R (h 0) (h 1) := by
  intro x hx
  rcases hx with ⟨-, ht, hlo, hup, -⟩
  rw [section4FlatteningW, section3LocalChart_pair_eq]
  exact ⟨Set.mem_univ _, ht, hlo, hup, by simpa using ht⟩

theorem section3LocalChart_gap_isOpen (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ε R : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R))
    (ξ : Section4FlatteningE (n - 1)) (s : ℝ) :
    IsOpen (section3GapSet Set.univ a Q ε R h ξ s) := by
  have h1 := section3_gap_set_isOpen a Q ε R h hh
  have h2 : IsOpen {x : Section4FlatteningE n | ‖(Q (x - a)).fst - ξ‖ < s} :=
    isOpen_lt (by fun_prop) continuous_const
  convert h1.inter h2 using 1
  ext x
  simp only [section3GapSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    sub_zero]
  tauto

theorem section3LocalChart_geom_pair {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → Section4FlatteningE d → ℝ} (hg : section3_graph_geometry R c₁ c₂ h) :
    section3_graph_geometry R c₁ c₂ (section4FlatteningPair (h 0) (h 1)) := by
  rwa [section3LocalChart_pair_eq]

end Gap

end PaperFormalization.Internal
