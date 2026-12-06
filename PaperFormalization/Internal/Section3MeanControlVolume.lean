module

public import PaperFormalization.Internal.Section3MeanControlPoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: the tangential test term

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The patch `N₂` is open and its weak gradient is the classical gradient of `v`. -/
theorem section3MC_grad_ae {n : ℕ} {ε R : ℝ} {a : E n}
    {Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)} {h : Fin 2 → E (n - 1) → ℝ}
    (W : TopologicalSpace.Opens (E n))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) (ξ : E (n - 1)) (s : ℝ)
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ s))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ s)] u.val.fst) :
    IsOpen (section3GapSet (W : Set (E n)) a Q ε R h ξ s) ∧
    (fun x => u.val.snd x) =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ s)]
      gradient v := by
  set N₂ := section3GapSet (W : Set (E n)) a Q ε R h ξ s with hN₂
  have hN₂eq := section3MC_gap_eq hW ξ s
  have hN₂open : IsOpen N₂ := by
    rw [hN₂, hN₂eq]
    have hc : Continuous fun x : E n => (Q (x - a)).fst := by fun_prop
    exact W.isOpen.inter (Metric.isOpen_ball.preimage hc)
  let N₂o : TopologicalSpace.Opens (E n) := ⟨N₂, hN₂open⟩
  have hN₂W : N₂o ≤ W := by
    intro x hx
    have hx' : x ∈ N₂ := hx
    rw [hN₂, hN₂eq] at hx'
    exact hx'.1
  have hwW : PaperFormalization.Sobolev.has_weak_gradient_on W u.val.fst u.val.snd :=
    u.property
  have hwN := has_weak_gradient_on_mono hwW hN₂W
  have hwv : PaperFormalization.Sobolev.has_weak_gradient_on N₂o v u.val.snd :=
    (has_weak_gradient_on_congr_ae (Ω := N₂o) hvu.symm (Filter.EventuallyEq.refl _ _)).mp hwN
  exact ⟨hN₂open, ae_eq_of_has_weak_gradient_on hwv
    (has_weak_gradient_on_gradient_of_contDiffOn N₂o hv)⟩

/-- The tangential test term in flattened product coordinates, with the classical gradient of
the C¹ representative `v` replacing the weak gradient. -/
theorem section3MC_volume_identity {n : ℕ} {ε R c₁ c₂ r : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) {ξ : E (n - 1)}
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Metric.ball ξ (2 * r))
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))]
      u.val.fst)
    (hint : Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x))
      (volume.restrict (W : Set (E n)))) :
    let Xc : ℝ → E (n - 1) → E n := fun z t =>
      a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))
    let F : E (n - 1) × ℝ → ℝ := fun p =>
      (ε + h 0 p.1 - h 1 p.1) / (2 * ε) * ∑ j, fderiv ℝ φ p.1 (EuclideanSpace.single j 1) *
        (fderiv ℝ (fun t => v (Xc p.2 t)) p.1 (EuclideanSpace.single j 1) -
          (fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1) +
            (fderiv ℝ (h 0) p.1 (EuclideanSpace.single j 1) -
              fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1)) * ((p.2 + ε) / (2 * ε))) *
            fderiv ℝ v (Xc p.2 p.1) (Q.symm (WithLp.toLp 2 (0, 1))))
    Integrable F ((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε))) ∧
    (∫ x in (W : Set (E n)), fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x)) =
      ∫ p, F p ∂((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε))) := by
  intro Xc F
  set N₂ := section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) with hN₂
  have hN₂eq := section3MC_gap_eq hW ξ (2 * r)
  have hN₂open : IsOpen N₂ := by
    rw [hN₂, hN₂eq]
    have hc : Continuous fun x : E n => (Q (x - a)).fst := by fun_prop
    exact W.isOpen.inter (Metric.isOpen_ball.preimage hc)
  let N₂o : TopologicalSpace.Opens (E n) := ⟨N₂, hN₂open⟩
  have hN₂W : N₂o ≤ W := by
    intro x hx
    have hx' : x ∈ N₂ := hx
    rw [hN₂, hN₂eq] at hx'
    exact hx'.1
  have hwW : PaperFormalization.Sobolev.has_weak_gradient_on W u.val.fst u.val.snd :=
    u.property
  have hwN := has_weak_gradient_on_mono hwW hN₂W
  have hwv : PaperFormalization.Sobolev.has_weak_gradient_on N₂o v u.val.snd :=
    (has_weak_gradient_on_congr_ae (Ω := N₂o) hvu.symm (Filter.EventuallyEq.refl _ _)).mp hwN
  have hgv := has_weak_gradient_on_gradient_of_contDiffOn N₂o hv
  have hgrad : (fun x => u.val.snd x) =ᵐ[volume.restrict N₂] gradient v :=
    ae_eq_of_has_weak_gradient_on hwv hgv
  have hP : ∀ᵐ x ∂volume.restrict (W : Set (E n)), x ∈ N₂ → u.val.snd x = gradient v x :=
    ae_restrict_of_ae ((ae_restrict_iff' hN₂open.measurableSet).mp hgrad)
  have hPp := section3MC_ae_transfer hn hε hR hc₁ hc₂ h hgeom a Q W hW hP
  have hchg := section3MC_change hn hε hc₁ h hgeom a Q (A := Metric.ball 0 R)
    Metric.isOpen_ball.measurableSet subset_rfl
  rw [section3MC_W_eq hW] at hchg
  obtain ⟨hI, hEq, _⟩ := hchg
  have hmeas : (volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
      (volume.restrict (Ioo (-ε) ε)) = ((volume : Measure (E (n - 1))).prod
        (volume : Measure ℝ)).restrict (Metric.ball 0 R ×ˢ Ioo (-ε) ε) :=
    Measure.prod_restrict _ _
  have hC1 := section3C1_graph_contDiffOn h hgeom
  have hae : (fun p : E (n - 1) × ℝ => (ε + h 0 p.1 - h 1 p.1) / (2 * ε) *
      fderiv ℝ (fun x => φ (Q (x - a)).fst)
        (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))
        (u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))) =ᵐ[
        (volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Ioo (-ε) ε))] F := by
    have hmem : ∀ᵐ p ∂((volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
        (volume.restrict (Ioo (-ε) ε))), p ∈ Metric.ball 0 R ×ˢ Ioo (-ε) ε := by
      rw [hmeas]
      exact ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)
    filter_upwards [hPp, hmem] with p hp hpm
    obtain ⟨t, z⟩ := p
    obtain ⟨ht, hz⟩ := hpm
    obtain ⟨hXW, hXt⟩ := section3MC_fibre_mem hn hε hc₁ h hgeom a Q hW ht hz
    have hfib := section3C1FlatteningMap_fibre ε h a Q t z
    simp only at hp ⊢
    rw [hfib] at hp hXW hXt ⊢
    simp only [F, Xc]
    congr 1
    rw [section3MC_test_grad a Q hφ, hXt]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases htb : t ∈ Metric.ball ξ (2 * r)
    · have hXN : a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) ∈ N₂ := by
        rw [hN₂, hN₂eq]
        exact ⟨hXW, by rw [hXt]; exact htb⟩
      rw [hp hXN, inner_gradient_left]
      have h0d : DifferentiableAt ℝ (h 0) t :=
        (hC1.1.differentiableOn one_ne_zero t ht).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
      have h1d : DifferentiableAt ℝ (h 1) t :=
        (hC1.2.differentiableOn one_ne_zero t ht).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
      have hvd : DifferentiableAt ℝ v (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) :=
        (hv.differentiableOn one_ne_zero _ hXN).differentiableAt (hN₂open.mem_nhds hXN)
      rw [section3MC_slice_deriv ε z h a Q h0d h1d hvd]
      ring
    · have hz0 : fderiv ℝ φ t = 0 := fderiv_of_notMem_tsupport ℝ (fun h' => htb (hφs h'))
      simp [hz0]
  rw [← hmeas] at hI hEq
  refine ⟨((hI _).mp hint).congr hae, ?_⟩
  rw [hEq]
  exact integral_congr_ae hae

/-- On fibres over the patch, the vertical derivative of the flattened function is bounded by
the thickness times the bound on `∂ₙ v`. -/
theorem section3MC_vertical_bound {n : ℕ} {ε R c₁ c₂ Sr : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) {B : Set (E (n - 1))}
    (hBR : B ⊆ Metric.ball 0 R) {N₂ : Set (E n)} {v : E n → ℝ} {G : E n → E n}
    (hP : ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
        (volume.restrict (Ioo (-ε) ε)),
      section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)) ∈ N₂ →
        G (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))) =
          gradient v (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))))
    (hS : ∀ x ∈ N₂, |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ Sr)
    (hXN : ∀ t ∈ B, ∀ z ∈ Ioo (-ε) ε,
      section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈ N₂)
    (hδ : ∀ t ∈ B, 0 ≤ ε + h 0 t - h 1 t) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R), t ∈ B →
      ∫ z in Ioo (-ε) ε, |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (Q.symm (WithLp.toLp 2 (t, z))))
            (G (section4FlatteningMap ε (h 0) (h 1) a Q
              (Q.symm (WithLp.toLp 2 (t, z))))))).snd| ≤ (ε + h 0 t - h 1 t) * Sr := by
  have hC1 := section3C1_graph_contDiffOn h hgeom
  filter_upwards [Measure.ae_ae_of_ae_prod hP] with t ht htB
  have hbound : ∀ᵐ z ∂volume.restrict (Ioo (-ε) ε),
      |(Q (ContinuousLinearMap.adjoint
          (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (Q.symm (WithLp.toLp 2 (t, z))))
            (G (section4FlatteningMap ε (h 0) (h 1) a Q
              (Q.symm (WithLp.toLp 2 (t, z))))))).snd| ≤
        (ε + h 0 t - h 1 t) / (2 * ε) * Sr := by
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with z hz hzI
    have hN := hXN t htB z hzI
    have hy : Q.symm (WithLp.toLp 2 (t, z)) ∈ section4FlatteningY Q ε R := by
      simp only [section4FlatteningY, mem_setOf_eq, LinearIsometryEquiv.apply_symm_apply,
        WithLp.toLp_fst, WithLp.toLp_snd]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hBR htB, abs_lt.mpr hzI⟩
    rw [section3MC_vertical_flux hε hc₁ h hgeom hC1 a Q hy, hz hN, inner_gradient_left]
    simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]
    rw [abs_mul, abs_of_nonneg (div_nonneg (hδ t htB) (by linarith))]
    exact mul_le_mul_of_nonneg_left (hS _ hN) (div_nonneg (hδ t htB) (by linarith))
  calc _ ≤ ∫ z in Ioo (-ε) ε, (ε + h 0 t - h 1 t) / (2 * ε) * Sr :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
          (integrableOn_const (by simp [Real.volume_Ioo])) hbound
    _ = (ε + h 0 t - h 1 t) * Sr := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        field_simp
        try ring

end PaperFormalization.Internal
