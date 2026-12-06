module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.Section2MatrixCaccioppoliEnergy
import PaperFormalization.Internal.Section2MatrixCaccioppoliCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! GT 8.36 route, matrix Hölder estimate: local Caccioppoli estimate (`section2_matrix_caccioppoli_statement`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The essential bound of `u` on `W ∩ s` as an a.e. statement on `W`. -/
theorem section2_matrix_caccioppoli_ess {n : ℕ} {W : 𝒪 n} {s : Set (𝔼 n)} (hs : MeasurableSet s)
    {f : 𝔼 n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (W : Set (𝔼 n)))) {K : ℝ}
    (hK : 0 ≤ K)
    (h : eLpNorm f ∞ (volume.restrict ((W : Set (𝔼 n)) ∩ s)) ≤ ENNReal.ofReal K) :
    ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), x ∈ s → |f x| ≤ K := by
  have hf' : AEStronglyMeasurable f (volume.restrict ((W : Set (𝔼 n)) ∩ s)) :=
    hf.mono_measure (Measure.restrict_mono_set volume Set.inter_subset_left)
  rw [eLpNorm_exponent_top hf'] at h
  have h' : ∀ᵐ x ∂volume.restrict ((W : Set (𝔼 n)) ∩ s), |f x| ≤ K :=
    (ae_le_eLpNormEssSup (μ := volume.restrict ((W : Set (𝔼 n)) ∩ s)) (f := f)).mono
      fun x hx => by
        have h2 := hx.trans h
        rw [Real.enorm_eq_ofReal_abs] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hK).mp h2
  rw [ae_restrict_iff' (W.isOpen.measurableSet.inter hs)] at h'
  rw [ae_restrict_iff' W.isOpen.measurableSet]
  filter_upwards [h'] with x hx hxW hxs using hx ⟨hxW, hxs⟩

/-- The gradient term `∫ u²|∇η|² ≤ Ku² L² |B(0,ρ)|`. -/
theorem section2_matrix_caccioppoli_grad_term {n : ℕ} {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) {x₀ : 𝔼 n} {ρ : ℝ} {η : 𝔼 n → ℝ} {L : ℝ}
    (hgc : Continuous (gradient η)) (hgL : ∀ y, ‖gradient η y‖ ≤ L)
    (hg0 : ∀ y, y ∉ Metric.ball x₀ ρ → gradient η y = 0) {a : 𝔼 n → ℝ}
    (ha : MemLp a 2 (volume.restrict (W : Set (𝔼 n)))) {Ku : ℝ}
    (hub : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), x ∈ Metric.ball x₀ ρ → |a x| ≤ Ku) :
    (∫ x, a x ^ 2 * ‖gradient η x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n))) ≤
      Ku ^ 2 * L ^ 2 * (volume (Metric.ball (0 : 𝔼 n) ρ)).toReal := by
  have hfin : IsFiniteMeasure (volume.restrict (W : Set (𝔼 n))) :=
    isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  have hint2 := section2_matrix_caccioppoli_int2 ha
    (hgc.aestronglyMeasurable (μ := volume.restrict (W : Set (𝔼 n)))) hgL
  have hind : Integrable ((Metric.ball x₀ ρ).indicator fun _ => Ku ^ 2 * L ^ 2)
      (volume.restrict (W : Set (𝔼 n))) :=
    (integrable_const (Ku ^ 2 * L ^ 2)).indicator Metric.isOpen_ball.measurableSet
  have hpt : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)),
      a x ^ 2 * ‖gradient η x‖ ^ 2 ≤ (Metric.ball x₀ ρ).indicator (fun _ => Ku ^ 2 * L ^ 2) x := by
    filter_upwards [hub] with x hx
    by_cases hxB : x ∈ Metric.ball x₀ ρ
    · rw [Set.indicator_of_mem hxB]
      have h1 := hx hxB
      have h2 := hgL x
      have h3 : a x ^ 2 ≤ Ku ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : ‖gradient η x‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hxB, hg0 x hxB, norm_zero]
      simp
  have hmono := integral_mono_ae hint2 hind hpt
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul] at hmono
  have hμb : (volume.restrict (W : Set (𝔼 n))).real (Metric.ball x₀ ρ) ≤
      (volume (Metric.ball (0 : 𝔼 n) ρ)).toReal := by
    rw [measureReal_def, ← Measure.addHaar_ball_center volume x₀ ρ]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne
      (Measure.le_iff'.mp Measure.restrict_le_self _)
  have hKL : 0 ≤ Ku ^ 2 * L ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hμb hKL]

/-- The local energy on `W ∩ B(x₀,ρ)` is bounded by the cutoff energy when `η = 1` there. -/
theorem section2_matrix_caccioppoli_local {n : ℕ} {W : 𝒪 n} {x₀ : 𝔼 n} {ρ : ℝ} {η : 𝔼 n → ℝ}
    (hηc : Continuous η) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη1 : ∀ y, y ∈ Metric.ball x₀ ρ → η y = 1) {G : 𝔼 n → 𝔼 n}
    (hG : MemLp G 2 (volume.restrict (W : Set (𝔼 n)))) :
    eLpNorm G 2 (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) ≤
      ENNReal.ofReal (Real.sqrt (∫ x, η x * η x * ‖G x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n)))) := by
  have hν : volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ) =
      (volume.restrict (W : Set (𝔼 n))).restrict (Metric.ball x₀ ρ) := by
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_comm]
  have hint1 := section2_matrix_caccioppoli_int1 hG
    (hηc.aestronglyMeasurable (μ := volume.restrict (W : Set (𝔼 n))))
    fun y => abs_le.mpr ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  have hG2 : MemLp G 2 (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) := by
    rw [hν]; exact hG.restrict _
  have hcongr : (∫ x in Metric.ball x₀ ρ, ‖G x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n))) =
      ∫ x in Metric.ball x₀ ρ, η x * η x * ‖G x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n)) :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => by
      simp only [hη1 x hx, one_mul]
  have hle : (∫ x, ‖G x‖ ^ 2 ∂volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) ≤
      ∫ x, η x * η x * ‖G x‖ ^ 2 ∂volume.restrict (W : Set (𝔼 n)) := by
    rw [hν, hcongr]
    exact setIntegral_le_integral hint1 (ae_of_all _ fun x =>
      mul_nonneg (mul_nonneg (hη01 x).1 (hη01 x).1) (sq_nonneg _))
  rw [section2_matrix_caccioppoli_eLpNorm_two hG2]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)

/-- Final arithmetic of the Caccioppoli estimate. -/
theorem section2_matrix_caccioppoli_arith {A B L Vb S Ku Kq : ℝ}
    (hE : 1 / 2 * A - 2 * B ≤ Kq * Ku * S) (hB : B ≤ Ku ^ 2 * L ^ 2 * Vb) (hL : 0 ≤ L)
    (hVb : 0 ≤ Vb) (hS : 0 ≤ S) (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq) :
    Real.sqrt A ≤ (2 * L * Real.sqrt Vb + 1) * (Ku + Kq) * (1 + S) := by
  have hm0 : 0 ≤ L * Real.sqrt Vb := mul_nonneg hL (Real.sqrt_nonneg _)
  have hm2 : (L * Real.sqrt Vb) ^ 2 = L ^ 2 * Vb := by rw [mul_pow, Real.sq_sqrt hVb]
  have hP0 : 0 ≤ (Ku + Kq) * (1 + S) := mul_nonneg (add_nonneg hKu hKq) (add_nonneg zero_le_one hS)
  have hKuP : Ku ≤ (Ku + Kq) * (1 + S) := by nlinarith
  have h1 : 2 * Kq * Ku ≤ (Ku + Kq) ^ 2 := by nlinarith [sq_nonneg (Ku - Kq)]
  have h2 : S ≤ (1 + S) ^ 2 := by nlinarith
  have hKuKqS : 2 * Kq * Ku * S ≤ ((Ku + Kq) * (1 + S)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul h1 h2 hS (sq_nonneg _)
  have hKu2 : Ku ^ 2 * (L * Real.sqrt Vb) ^ 2 ≤
      ((Ku + Kq) * (1 + S)) ^ 2 * (L * Real.sqrt Vb) ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKu hKuP 2) (sq_nonneg _)
  have hA : A ≤ 4 * (Ku ^ 2 * (L * Real.sqrt Vb) ^ 2) + 2 * Kq * Ku * S := by
    rw [hm2]; nlinarith
  have hY0 : 0 ≤ (2 * L * Real.sqrt Vb + 1) * (Ku + Kq) * (1 + S) :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hL)
      (Real.sqrt_nonneg _)) zero_le_one) (add_nonneg hKu hKq)) (add_nonneg zero_le_one hS)
  have he : (2 * L * Real.sqrt Vb + 1) * (Ku + Kq) * (1 + S) =
      (2 * (L * Real.sqrt Vb) + 1) * ((Ku + Kq) * (1 + S)) := by ring
  have hgoal : A ≤ ((2 * L * Real.sqrt Vb + 1) * (Ku + Kq) * (1 + S)) ^ 2 := by
    rw [he]
    nlinarith [mul_nonneg hm0 (sq_nonneg ((Ku + Kq) * (1 + S)))]
  calc Real.sqrt A ≤ Real.sqrt (((2 * L * Real.sqrt Vb + 1) * (Ku + Kq) * (1 + S)) ^ 2) :=
        Real.sqrt_le_sqrt hgoal
    _ = _ := Real.sqrt_sq hY0

/-- Local Caccioppoli estimate (`section2_matrix_caccioppoli_statement`). -/
theorem section2_matrix_caccioppoli :
  ∀ (n : ℕ) (hn : 2 ≤ n) (r : ℝ), 0 < r →
  ∃ C : ℝ, 0 < C ∧
  ∀ (x₀ : 𝔼 n) (W : 𝒪 n) (hWb : Bornology.IsBounded (W : Set (𝔼 n)))
    (hWL : Geometry.has_lipschitz_boundary W) (Γ : Set (𝔼 n)),
  Γ ⊆ frontier (W : Set (𝔼 n)) →
  let σΓ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict (Γ ∩ Metric.ball x₀ (4 * r))
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) (Ku Kq : ℝ), 0 ≤ Ku → 0 ≤ Kq →
  eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
    (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku →
  AEStronglyMeasurable q σΓ →
  (∀ᵐ x ∂σΓ, |q x| ≤ Kq) →
  (∀ v : ↥(Sobolev.h1_subspace W),
    (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
    (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
      ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x ∂σΓ) →
  eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) 2 (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (2 * r))) ≤
    ENNReal.ofReal (C * (Ku + Kq) * (1 + (σΓ Set.univ).toReal)) := by
  intro n hn r hr
  obtain ⟨η₀, L, hL0, hη₀, hη01, hηone, hη0, hgη0, hgL⟩ := section2_matrix_caccioppoli_bump n hr
  have hVb0 : 0 ≤ (volume (Metric.ball (0 : 𝔼 n) (4 * r))).toReal := ENNReal.toReal_nonneg
  refine ⟨2 * L * Real.sqrt (volume (Metric.ball (0 : 𝔼 n) (4 * r))).toReal + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg zero_le_two hL0) (Real.sqrt_nonneg _))
      one_pos, ?_⟩
  intro x₀ W hWb hWL Γ hΓ σΓ u q Ku Kq hKu hKq hub _hqm hqb hid
  obtain ⟨η, hηdef⟩ : ∃ η : 𝔼 n → ℝ, η = fun y => η₀ (y - x₀) := ⟨_, rfl⟩
  have hηv : ∀ y, η y = η₀ (y - x₀) := fun y => by rw [hηdef]
  have hη : ContDiff ℝ ∞ η := by
    rw [hηdef]; exact hη₀.comp (contDiff_id.sub contDiff_const)
  have hgη : ∀ y, gradient η y = gradient η₀ (y - x₀) := fun y => by
    rw [hηdef]; exact section2_matrix_caccioppoli_gradient_translate η₀ x₀ y
  have hη01' : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := fun y => by rw [hηv]; exact hη01 _
  have hη0' : ∀ y, y ∉ Metric.ball x₀ (3 * r) → η y = 0 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
    rw [hηv]; exact hη0 _ hy
  have hηone' : ∀ y, y ∈ Metric.ball x₀ (2 * r) → η y = 1 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [hηv]; exact hηone _ hy.le
  have hgL' : ∀ y, ‖gradient η y‖ ≤ L := fun y => by rw [hgη]; exact hgL _
  have hg0' : ∀ y, y ∉ Metric.ball x₀ (4 * r) → gradient η y = 0 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
    rw [hgη]; exact hgη0 _ (by linarith)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hgc : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (𝔼 n)).symm.continuous.comp (hη1.continuous_fderiv one_ne_zero)
  have hub' := section2_matrix_caccioppoli_ess Metric.isOpen_ball.measurableSet
    (Lp.aestronglyMeasurable u.val.fst) hKu hub
  have hE := section2_matrix_caccioppoli_energy hn hr x₀ hWb hWL hΓ u q hKu hKq hub' hqb hid hη
    hη01' hη0' hgL'
  have hB := section2_matrix_caccioppoli_grad_term hWb hgc hgL' hg0' (Lp.memLp u.val.fst) hub'
  have hloc := section2_matrix_caccioppoli_local hη.continuous hη01' hηone' (Lp.memLp u.val.snd)
  exact hloc.trans (ENNReal.ofReal_le_ofReal
    (section2_matrix_caccioppoli_arith hE hB hL0 hVb0 ENNReal.toReal_nonneg hKu hKq))

end PaperFormalization.Internal

end
