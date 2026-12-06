module

public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: patch bounds from the first estimate of Theorem 3.1. On every legal patch
`r(ξ)‖∇V‖ ≤ A K` and `∇V` is `θ`-Hölder, with `A = C₁ (3 + 2R)` chosen before `γ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Average L² of a function bounded by `K` on the set. -/
theorem section5_vd_averageL2_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hfm : AEStronglyMeasurable f (volume.restrict S))
    (hf : ∀ᵐ x ∂volume.restrict S, |f x| ≤ K) :
    section3AverageL2 S f ≤ ENNReal.ofReal K := by
  unfold section3AverageL2
  have hae : ∀ᵐ x ∂((volume S)⁻¹ • volume.restrict S), ‖f x‖ ≤ K := by
    have := Measure.ae_smul_measure hf (volume S)⁻¹
    simpa [Real.norm_eq_abs] using this
  refine (eLpNorm_le_of_ae_bound (hfm.smul_measure _) hae).trans ?_
  have hu : ((volume S)⁻¹ • volume.restrict S) Set.univ ≤ 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    by_cases h0 : volume S = 0
    · rw [h0, mul_zero]; exact zero_le_one
    by_cases ht : volume S = ⊤
    · rw [ht, ENNReal.inv_top, zero_mul]; exact zero_le_one
    · rw [ENNReal.inv_mul_cancel h0 ht]
  calc ((volume S)⁻¹ • volume.restrict S) Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal K
      ≤ 1 * ENNReal.ofReal K := by
        gcongr
        exact ENNReal.rpow_le_one hu (by norm_num)
    _ = ENNReal.ofReal K := one_mul _

/-- Hölder seminorm is monotone in the set (real-valued). -/
theorem section5_vd_holderSeminorm_mono {d : ℕ} (β : ℝ≥0) {S T : Set (EuclideanSpace ℝ (Fin d))} (hST : S ⊆ T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : section3HolderSeminorm β T f ≤ ENNReal.ofReal M) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M := by
  have hp := section3_first_estimate_pairs_of_holderSeminorm_le β T f M hM hf
  exact section3_first_estimate_holderSeminorm_le_of_pairs β S f M hM
    fun x hx y hy => hp x (hST hx) y (hST hy)

theorem section5_vd_rpow_le {r : ℝ} (hr : 0 ≤ r) {θ : ℝ≥0} (hθ1 : θ ≤ 1) : r ^ (θ : ℝ) ≤ 1 + r := by
  rcases le_total r 1 with h1 | h1
  · have := Real.rpow_le_one hr h1 θ.coe_nonneg
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h1 (show (θ : ℝ) ≤ 1 by exact_mod_cast hθ1)
    rw [Real.rpow_one] at this
    linarith

/-- From `ofReal r * X ≤ ofReal M` with `r > 0`, `X ≤ ofReal (M / r)`. -/
theorem section5_vd_ennreal_div {r M : ℝ} (hr : 0 < r) {X Y : ℝ≥0∞} (h : ENNReal.ofReal r * X + Y ≤ ENNReal.ofReal M) :
    X ≤ ENNReal.ofReal (M / r) := by
  have h' : ENNReal.ofReal r * X ≤ ENNReal.ofReal M := le_trans le_self_add h
  rw [ENNReal.ofReal_div_of_pos hr]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr)) (Or.inl ENNReal.ofReal_ne_top)]
  rwa [mul_comm]

theorem section5_vd_ennreal_div' {r M : ℝ} (hr : 0 < r) {X Y : ℝ≥0∞} (h : Y + ENNReal.ofReal r * X ≤ ENNReal.ofReal M) :
    X ≤ ENNReal.ofReal (M / r) := by
  rw [add_comm] at h
  exact section5_vd_ennreal_div hr h

/-- The arithmetic of the first estimate of Theorem 3.1 on one patch. -/
theorem section5_vd_patch_bounds {n : ℕ} {N N₂ : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {V u0 : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {θ : ℝ≥0} {r C₁ K R : ℝ} (hr : 0 < r) (hθ1 : θ < 1) (hC₁ : 0 < C₁) (hK : 0 ≤ K) (hR : 0 < R)
    (hrR : r ≤ R)
    (havg : section3AverageL2 N₂ (fun x => u0 x - (g 0 0 + g 1 0) / 2) ≤ ENNReal.ofReal K)
    (hg0 : ∀ i, g i 0 = 0)
    (hG : section3HolderSeminorm θ S (g 0) + section3HolderSeminorm θ S (g 1) ≤ ENNReal.ofReal (2 * K))
    (key1 : ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) +
        ENNReal.ofReal (r ^ (1 + (θ : ℝ))) * section3HolderSeminorm θ N (fderiv ℝ V) ≤
      ENNReal.ofReal C₁ * (section3AverageL2 N₂ (fun x => u0 x - (g 0 0 + g 1 0) / 2) +
        ENNReal.ofReal (r * |g 0 0 - g 1 0|) +
        ENNReal.ofReal (r ^ (θ : ℝ)) * (section3HolderSeminorm θ S (g 0) + section3HolderSeminorm θ S (g 1)))) :
    (∀ x ∈ N, r * ‖fderiv ℝ V x‖ ≤ C₁ * (3 + 2 * R) * K) ∧
    (∀ x ∈ N, ∀ y ∈ N, ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤
      C₁ * (3 + 2 * R) * K / r ^ (1 + (θ : ℝ)) * ‖x - y‖ ^ (θ : ℝ)) := by
  have hJ : ENNReal.ofReal (r * |g 0 0 - g 1 0|) = 0 := by simp [hg0]
  have hrθ : r ^ (θ : ℝ) ≤ 1 + R := by
    have := section5_vd_rpow_le hr.le hθ1.le
    linarith
  have hRHS : ENNReal.ofReal C₁ * (section3AverageL2 N₂ (fun x => u0 x - (g 0 0 + g 1 0) / 2) +
        ENNReal.ofReal (r * |g 0 0 - g 1 0|) +
        ENNReal.ofReal (r ^ (θ : ℝ)) * (section3HolderSeminorm θ S (g 0) + section3HolderSeminorm θ S (g 1))) ≤
      ENNReal.ofReal (C₁ * (3 + 2 * R) * K) := by
    rw [hJ, add_zero]
    calc _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K + ENNReal.ofReal (1 + R) * ENNReal.ofReal (2 * K)) := by
          gcongr
      _ = ENNReal.ofReal (C₁ * (3 + 2 * R) * K) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hK (by positivity),
            ← ENNReal.ofReal_mul hC₁.le]
          congr 1; ring
  have hL := key1.trans hRHS
  have hsup := section5_vd_ennreal_div hr hL
  have hhol := section5_vd_ennreal_div' (by positivity : 0 < r ^ (1 + (θ : ℝ))) hL
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := (section3SupNorm_le_iff N (fderiv ℝ V) _ (by positivity)).1 hsup x hx
    rw [le_div_iff₀ hr] at this
    linarith
  · exact section3_first_estimate_pairs_of_holderSeminorm_le θ N (fderiv ℝ V) _ (by positivity) hhol
      x hx y hy

theorem section5_vd_patch (hS3 : section3_local_estimates_statement) (n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0)
    (hθ : 0 < θ) (hθ1 : θ < 1) (γ₀ R c₁ c₂ : ℝ) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (γ : ℝ), γ₀ ≤ γ →
    ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
    ∀ (a : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    Section3.section3_graph_geometry R c₁ c₂ h →
    ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
    ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
      (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
    Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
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
  obtain ⟨C₁, hC₁, hA1⟩ := section5_s3_global_representative hS3 n hn θ hθ hθ1 γ₀ R c₁ c₂ hγ₀ hR
    hc₁ hc₂
  refine ⟨C₁ * (3 + 2 * R), by positivity, ?_⟩
  intro γ hγ ε hε hεR hεR2 a Q h hg W hb hl hW g u V K hK hrob hV hVu hVK hg0 hgK ξ hξ
  obtain ⟨C₂, -, hA1γ⟩ := hA1 γ hγ
  clear hA1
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
  have key1 := (hA1γ ε hε hεR a Q h hg W hb hl hW g u V hgH hrob hV hVu x₀ hx₀c hlegal).1
  clear hA1γ
  rw [hξx₀] at key1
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
