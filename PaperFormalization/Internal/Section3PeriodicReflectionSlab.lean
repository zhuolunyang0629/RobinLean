module

public import PaperFormalization.Internal.Section3PeriodicReflectionTransport
public import PaperFormalization.Internal.Section3PeriodicReflectionCutoff
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Integration by parts on the open slab for tests that reach the faces (horizontal directions, or
tests vanishing linearly at the faces). -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabIBP

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- The cutoff test `z ↦ bump(z_n) Θ z`, a genuine test function on the open slab. -/
@[expose] noncomputable def section3ReflSlabTest {ρ r : ℝ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 r) (m : ℕ)
    (Θ : EuclideanSpace ℝ (Fin n) → ℝ) (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hcΘ : HasCompactSupport Θ)
    (hsΘ : tsupport Θ ⊆ {z | ‖(Q z).fst‖ < ρ}) : TestFunction W ℝ ⊤ :=
  ⟨fun z => section3ReflBump r m ((Q z).snd) * Θ z,
    ((section3_refl_bump_contDiff r m).comp (section3ReflHeight Q).contDiff).mul hΘ,
    hcΘ.mul_left, by
      intro z hz
      rw [hW]
      have hz1 : z ∈ tsupport Θ := tsupport_mul_subset_right hz
      have hz2 : z ∈ tsupport (fun z => section3ReflBump r m ((Q z).snd)) :=
        tsupport_mul_subset_left hz
      have hcl : tsupport (fun z => section3ReflBump r m ((Q z).snd)) ⊆
          {z | 1 ≤ ((m : ℝ) + 1) * (r - (Q z).snd)} ∩
            {z | 1 ≤ ((m : ℝ) + 1) * (r + (Q z).snd)} := by
        apply closure_minimal
        · intro y hy
          exact section3_refl_bump_support hy
        · exact (isClosed_le continuous_const
            (continuous_const.mul (continuous_const.sub (section3_refl_continuous_snd Q)))).inter
            (isClosed_le continuous_const
            (continuous_const.mul (continuous_const.add (section3_refl_continuous_snd Q))))
      obtain ⟨h1, h2⟩ := hcl hz2
      have h1' : (1 : ℝ) ≤ ((m : ℝ) + 1) * (r - (Q z).snd) := h1
      have h2' : (1 : ℝ) ≤ ((m : ℝ) + 1) * (r + (Q z).snd) := h2
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine ⟨hsΘ hz1, ?_⟩
      rw [sub_zero, abs_lt]
      constructor
      · by_contra hc
        push_neg at hc
        nlinarith
      · by_contra hc
        push_neg at hc
        nlinarith⟩

theorem section3_refl_slabTest_fderiv (r : ℝ) (m : ℕ) {Θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΘ : ContDiff ℝ 1 Θ) (z u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => section3ReflBump r m ((Q z).snd) * Θ z) z u =
      section3ReflBumpDeriv r m ((Q z).snd) * (Q u).snd * Θ z +
        section3ReflBump r m ((Q z).snd) * fderiv ℝ Θ z u := by
  have hb : HasFDerivAt (fun z => section3ReflBump r m ((Q z).snd))
      (section3ReflBumpDeriv r m ((Q z).snd) • section3ReflHeight Q) z :=
    (section3_refl_bump_hasDerivAt r m _).comp_hasFDerivAt z (section3ReflHeight Q).hasFDerivAt
  have hΘd : HasFDerivAt Θ (fderiv ℝ Θ z) z := (hΘ.differentiable one_ne_zero z).hasFDerivAt
  have hf : fderiv ℝ (fun z => section3ReflBump r m ((Q z).snd) * Θ z) z =
      section3ReflBump r m ((Q z).snd) • fderiv ℝ Θ z +
        Θ z • (section3ReflBumpDeriv r m ((Q z).snd) • section3ReflHeight Q) :=
    (hb.mul hΘd).fderiv
  rw [hf]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    section3_refl_height_apply]
  ring

/-- Integrability of the weak-gradient pairing for a compact C¹ test. -/
theorem section3_refl_pair_integrable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwL : MemLp w 2 μ) (hDL : MemLp Dw 2 μ) (u : EuclideanSpace ℝ (Fin n))
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ} (hΘ : ContDiff ℝ 1 Θ) (hcΘ : HasCompactSupport Θ) :
    Integrable (fun z => Θ z * inner ℝ u (Dw z) + fderiv ℝ Θ z u * w z) μ :=
  (((hDL.integrable one_le_two).const_inner u).mul_of_top_right
    (hΘ.continuous.memLp_top_of_hasCompactSupport hcΘ μ)).add
    ((hwL.integrable one_le_two).mul_of_top_right
      (gt836Reflection_test_direction_memLp u hΘ hcΘ μ))

/-- Integration by parts on the open slab for tests reaching the faces: allowed in horizontal
directions, or for tests vanishing linearly at the faces (cutoff argument). -/
theorem section3_refl_slab_ibp {ρ r : ℝ} (hr : 0 < r)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 r)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Sobolev.has_weak_gradient_on W w Dw)
    (hwL : MemLp w 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hDL : MemLp Dw 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (u : EuclideanSpace ℝ (Fin n)) {Θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hcΘ : HasCompactSupport Θ)
    (hsΘ : tsupport Θ ⊆ {z | ‖(Q z).fst‖ < ρ}) {L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ z ∈ section3ReflBox Q ρ 0 r, |(Q u).snd * Θ z| ≤ L * (r - |(Q z).snd|)) :
    ∫ z in (W : Set (EuclideanSpace ℝ (Fin n))),
      (Θ z * inner ℝ u (Dw z) + fderiv ℝ Θ z u * w z) = 0 := by
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [hW]
    exact (section3_refl_box_volume_lt_top Q hr).ne)
  have hΘ1 : ContDiff ℝ 1 Θ := hΘ.of_le (by simp)
  let K := fun z => Θ z * inner ℝ u (Dw z) + fderiv ℝ Θ z u * w z
  have hui : Integrable w μ := hwL.integrable one_le_two
  have hK : Integrable K μ := section3_refl_pair_integrable hwL hDL u hΘ1 hcΘ
  obtain ⟨C, hC, hb⟩ := gt836Reflection_transition_deriv_bound
  let M' : ℝ := L * (4 * C)
  let E := fun (m : ℕ) z => section3ReflBumpDeriv r m ((Q z).snd) * ((Q u).snd * Θ z) * w z
  let H := fun (m : ℕ) z => section3ReflBump r m ((Q z).snd) * K z + E m z
  have hmem : ∀ᵐ z ∂μ, z ∈ section3ReflBox Q ρ 0 r := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    rw [← hW]
    exact hz
  have hzero (m : ℕ) : ∫ z, H m z ∂μ = 0 := by
    let φ := section3ReflSlabTest Q W hW m Θ hΘ hcΘ hsΘ
    have hh := gt836Reflection_weak_test hw u φ
    rw [← hh.2]
    apply integral_congr_ae
    filter_upwards with z
    have hd := section3_refl_slabTest_fderiv Q r m hΘ1 z u
    change H m z = section3ReflBump r m ((Q z).snd) * Θ z * inner ℝ u (Dw z) +
      fderiv ℝ (fun z => section3ReflBump r m ((Q z).snd) * Θ z) z u * w z
    rw [hd]
    simp only [H, E, K]
    ring
  have hHm (m : ℕ) : AEStronglyMeasurable (H m) μ := by
    have hbc : Continuous (fun z => section3ReflBump r m ((Q z).snd)) :=
      (section3_refl_bump_contDiff r m).continuous.comp (section3_refl_continuous_snd Q)
    have hbdc : Continuous (fun z => section3ReflBumpDeriv r m ((Q z).snd)) :=
      (section3_refl_bumpDeriv_continuous r m).comp (section3_refl_continuous_snd Q)
    exact (hbc.aestronglyMeasurable.mul hK.aestronglyMeasurable).add
      ((hbdc.mul (continuous_const.mul hΘ.continuous)).aestronglyMeasurable.mul
        hwL.aestronglyMeasurable)
  have hdom : Integrable (fun z => ‖K z‖ + M' * ‖w z‖) μ :=
    hK.norm.add (hui.norm.const_mul M')
  have hbound (m : ℕ) : ∀ᵐ z ∂μ, ‖H m z‖ ≤ ‖K z‖ + M' * ‖w z‖ := by
    filter_upwards [hmem] with z hz
    have hs : |(Q z).snd| < r := by
      have := hz.2
      rwa [sub_zero] at this
    obtain ⟨c1, c1'⟩ := section3_refl_cut_range m (r - (Q z).snd)
    obtain ⟨c2, c2'⟩ := section3_refl_cut_range m (r + (Q z).snd)
    have c0 : 0 ≤ section3ReflBump r m ((Q z).snd) := mul_nonneg c1 c2
    have c0' : section3ReflBump r m ((Q z).snd) ≤ 1 := mul_le_one₀ c1' c2 c2'
    have h1 := section3_refl_bumpDeriv_bound hC hb r m hs
    have h2 := hbd z hz
    have hE : ‖E m z‖ ≤ M' * ‖w z‖ := by
      calc ‖E m z‖ = |section3ReflBumpDeriv r m ((Q z).snd)| * |(Q u).snd * Θ z| * ‖w z‖ := by
            simp only [E, norm_mul, Real.norm_eq_abs, abs_mul]
        _ ≤ |section3ReflBumpDeriv r m ((Q z).snd)| * (L * (r - |(Q z).snd|)) * ‖w z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
              (norm_nonneg _)
        _ = L * (|section3ReflBumpDeriv r m ((Q z).snd)| * (r - |(Q z).snd|)) * ‖w z‖ := by
            ring
        _ ≤ L * (4 * C) * ‖w z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg c0]
          exact mul_le_of_le_one_left (norm_nonneg _) c0') hE)
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun m => H m z) atTop (𝓝 (K z)) := by
    filter_upwards [hmem] with z hz
    have hs : |(Q z).snd| < r := by
      have := hz.2
      rwa [sub_zero] at this
    apply tendsto_const_nhds.congr'
    filter_upwards [section3_refl_bump_eventually hs] with m hm
    simp only [H, E, hm.1, hm.2, zero_mul, one_mul, add_zero]
  have ht := tendsto_integral_of_dominated_convergence (fun z => ‖K z‖ + M' * ‖w z‖)
    hHm hdom hbound hlim
  exact tendsto_nhds_unique ht (by simpa only [hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

/-- A Lipschitz function vanishing on both faces is `O(distance to the faces)`. -/
theorem section3_refl_face_bound {r : ℝ} (hr : 0 < r) {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ≥0} (hΨ : LipschitzWith L Ψ)
    (hface : ∀ z, |(Q z).snd| = r → Ψ z = 0) (z : EuclideanSpace ℝ (Fin n))
    (hz : |(Q z).snd| < r) : |Ψ z| ≤ L * (r - |(Q z).snd|) := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hz
  have hdist (t : ℝ) : dist z (z + t • section3ReflUp Q) = |t| := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, section3_refl_norm_up,
      mul_one, Real.norm_eq_abs]
  have htop : Ψ (z + (r - (Q z).snd) • section3ReflUp Q) = 0 := by
    apply hface
    rw [section3_refl_snd_add, add_sub_cancel, abs_of_pos hr]
  have hbot : Ψ (z + (-r - (Q z).snd) • section3ReflUp Q) = 0 := by
    apply hface
    rw [section3_refl_snd_add, add_sub_cancel, abs_neg, abs_of_pos hr]
  have h1 : |Ψ z| ≤ L * (r - (Q z).snd) := by
    have := hΨ.dist_le_mul z (z + (r - (Q z).snd) • section3ReflUp Q)
    rw [htop, hdist, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r - (Q z).snd)]
      at this
    exact this
  have h2 : |Ψ z| ≤ L * (r + (Q z).snd) := by
    have := hΨ.dist_le_mul z (z + (-r - (Q z).snd) • section3ReflUp Q)
    rw [hbot, hdist, Real.dist_eq, sub_zero, abs_of_neg (by linarith : -r - (Q z).snd < 0)]
      at this
    calc |Ψ z| ≤ L * -(-r - (Q z).snd) := this
      _ = L * (r + (Q z).snd) := by ring
  rcases le_total 0 (Q z).snd with h | h
  · rw [abs_of_nonneg h]
    exact h1
  · rw [abs_of_nonpos h, sub_neg_eq_add]
    exact h2

end SlabIBP

end PaperFormalization.Internal
