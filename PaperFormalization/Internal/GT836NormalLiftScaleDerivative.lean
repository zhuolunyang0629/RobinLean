module

public import PaperFormalization.Internal.GT836NormalLiftScaleKernel

/-! # Hölder scale derivative of variable-scale mollification -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

theorem gt836_mollify_scale_derivative_identity
    {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => gt836_mollify ρ h s x) t =
      ∫ z, (-(t ^ (d + 1))⁻¹ *
        gt836_scaleKernelGenerator ρ (t⁻¹ • z)) * h (x - z) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let S : Set ℝ := Set.Ioo 0 (2 * t)
  let k : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * t)
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z => gt836_scaledKernel ρ s z
  have htS : t ∈ S := by simp [S, ht]
  have hS : IsOpen S := isOpen_Ioo
  have hk : IsCompact k := isCompact_closedBall 0 (2 * t)
  have hgs : ∀ s z, s ∈ S → z ∉ k → g s z = 0 := by
    intro s z hs' hz
    have hspos : 0 < s := hs'.1
    have hsle : |s| ≤ 2 * t := by rw [abs_of_pos hspos]; exact hs'.2.le
    by_contra hg
    have hb := gt836_scaledKernel_support hs hspos.ne' z hg
    exact hz (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hb.trans hsle))
  have hgjoint := gt836_scaledKernel_contDiff_joint_positive hρ
  have hg : ContDiffOn ℝ ∞ ↿g (S ×ˢ Set.univ) := by
    intro p hp
    have hpos : p ∈ {q : ℝ × EuclideanSpace ℝ (Fin d) | 0 < q.1} := by
      change 0 < p.1
      exact hp.1.1
    have hsub : S ×ˢ Set.univ ⊆
        {q : ℝ × EuclideanSpace ℝ (Fin d) | 0 < q.1} := by
      intro q hq
      change 0 < q.1
      exact hq.1.1
    exact (hgjoint p hpos).mono hsub
  have hFD := hasFDerivAt_convolution_right_with_param (μ := volume) L.flip hS hk hgs
    hh.locallyIntegrable (hg.of_le (by simp)) (t, x) htS
  have hcurve := HasFDerivAt.comp (x := t)
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      (h ⋆[L.flip, volume] g q.1) q.2)
    (f := fun s : ℝ => (s, x)) hFD (hasFDerivAt_prodMk_left t x)
  have hcurveD := hcurve.hasDerivAt
  have hconvM (s : ℝ) (hs0 : s ≠ 0) :
      (h ⋆[L.flip, volume] (fun z => gt836_scaledKernel ρ s z)) x =
        gt836_mollify ρ h s x := by
    rw [← convolution_flip]
    simpa [convolution_def, L, smul_eq_mul] using
      (gt836_mollify_eq_scaled_integral ρ h hs0 x).symm
  have hevent : (fun s => gt836_mollify ρ h s x) =ᶠ[𝓝 t]
      (fun s => (h ⋆[L.flip, volume] (fun z => g s z)) x) := by
    filter_upwards [hS.mem_nhds htS] with s hs'
    exact (hconvM s hs'.1.ne').symm
  let v : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  have hg' : ContinuousOn (fderiv ℝ ↿g) (S ×ˢ Set.univ) :=
    hg.continuousOn_fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)
  have hderivCont : Continuous (fun z => fderiv ℝ ↿g (t, z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hp : (t, z) ∈ S ×ˢ Set.univ := ⟨htS, Set.mem_univ z⟩
    have hu := hg'.continuousAt
      ((hS.prod isOpen_univ).mem_nhds hp)
    have hv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) => (t, y)) z :=
      continuousAt_const.prodMk continuousAt_id
    exact hu.comp hv
  have hderivZero (z : EuclideanSpace ℝ (Fin d)) (hz : z ∉ k) :
      fderiv ℝ ↿g (t, z) = 0 := by
    refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
    have hM1 : S ∈ 𝓝 t := hS.mem_nhds htS
    have hM2 : kᶜ ∈ 𝓝 z := hk.isClosed.isOpen_compl.mem_nhds hz
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod hM1 hM2] with q hq
    exact hgs q.1 q.2 hq.1 hq.2
  have hderivCompact : HasCompactSupport (fun z => fderiv ℝ ↿g (t, z)) :=
    HasCompactSupport.intro hk hderivZero
  have hderivKernel (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ ↿g (t, z) (ContinuousLinearMap.inl ℝ ℝ _ 1) =
        -(t ^ (d + 1))⁻¹ * gt836_scaleKernelGenerator ρ (t⁻¹ • z) := by
    have hp : (t, z) ∈ S ×ˢ Set.univ := ⟨htS, Set.mem_univ z⟩
    have hct := (hg.contDiffAt ((hS.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
    have hc := HasFDerivAt.comp (x := t)
      (g := fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        gt836_scaledKernel ρ q.1 q.2)
      (f := fun s : ℝ => (s, z)) hct.hasFDerivAt
      (hasFDerivAt_prodMk_left t z)
    have hcurveDeriv := hc.hasDerivAt.deriv
    have heq : deriv (fun s : ℝ => gt836_scaledKernel ρ s z) t =
        fderiv ℝ ↿g (t, z) (ContinuousLinearMap.inl ℝ ℝ _ 1) := by
      simpa [Function.comp_def, Function.uncurry_apply_pair, g,
        ContinuousLinearMap.comp_apply] using hcurveDeriv
    rw [← gt836_scaledKernel_scale_derivative (hρ.of_le (by simp)) ht z]
    exact heq.symm
  have happly := convolution_precompR_apply L.flip (μ := volume) hh.locallyIntegrable
    hderivCompact hderivCont x v
  rw [hevent.deriv_eq]
  change deriv ((fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
    (h ⋆[L.flip, volume] g q.1) q.2) ∘ fun s : ℝ => (s, x)) t = _
  rw [hcurveD.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  calc
    ((h ⋆[L.flip.precompR (ℝ × EuclideanSpace ℝ (Fin d)), volume]
        (fun z => fderiv ℝ ↿g (t, z))) x) (ContinuousLinearMap.inl ℝ ℝ _ 1) =
        (h ⋆[L.flip, volume] (fun z => fderiv ℝ ↿g (t, z)
          (ContinuousLinearMap.inl ℝ ℝ _ 1))) x := by
            simpa [v] using happly
    _ = ((fun z => fderiv ℝ ↿g (t, z)
          (ContinuousLinearMap.inl ℝ ℝ _ 1)) ⋆[L, volume] h) x := by
            rw [convolution_flip]
    _ = ∫ z, (-(t ^ (d + 1))⁻¹ *
          gt836_scaleKernelGenerator ρ (t⁻¹ • z)) * h (x - z) := by
            simp only [convolution_def, L]
            exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
              change (ContinuousLinearMap.lsmul ℝ ℝ
                ((fderiv ℝ ↿g (t, z)) (ContinuousLinearMap.inl ℝ ℝ _ 1)))
                  (h (x - z)) = _
              rw [hderivKernel z]
              simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul])

end PaperFormalization.Internal

end
