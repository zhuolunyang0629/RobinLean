module

public import PaperFormalization.Internal.GT836TraceChartStatement
public import PaperFormalization.Internal.GT836TraceChartMeasure
public import PaperFormalization.Internal.H1SmoothDensity
public import PaperFormalization.Internal.H1GraphAlgebra
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.SmoothH1
public import PaperFormalization.Internal.WeakGradientBasic

/-! # V09a: pullbacks of `H¹` functions through a `C¹` chart

Cut-off composites of ambient `C¹` functions with the chart, their `H¹` realizations, and the
convergence of pullback sequences in `H¹` (a Cauchy argument; the limit is identified through
the first component, so no chain rule for the limit is needed). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836TraceChart

/-- Cut-off composite of a `C¹` ambient function with a `C¹` chart. -/
theorem cutoff_comp {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O' K : Set (EuclideanSpace ℝ (Fin n))} (hO' : IsOpen O') (hKO : K ⊆ O')
    (hΦ : ContDiffOn ℝ 1 Φ O') {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ O')
    (hχone : χ =ᶠ[𝓝ˢ K] (fun _ ↦ (1 : ℝ)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => χ x * f (Φ x)) ∧ HasCompactSupport (fun x => χ x * f (Φ x)) ∧
      (∀ x ∈ K, χ x * f (Φ x) = f (Φ x)) ∧
      ∀ x ∈ K, gradient (fun x => χ x * f (Φ x)) x =
        (ContinuousLinearMap.adjoint (fderiv ℝ Φ x)) (gradient f (Φ x)) := by
  have hloc (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) :
      (fun y => χ y * f (Φ y)) =ᶠ[𝓝 x] fun y => f (Φ y) := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O'
    · exact (hχ.of_le (by simp)).contDiffAt.mul
        ((hf.comp_contDiffOn hΦ).contDiffAt (hO'.mem_nhds hx))
    · have hxs : x ∉ tsupport χ := fun h => hx (hsχ h)
      have hz : (fun y => χ y * f (Φ y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
        simp only [hy, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact HasCompactSupport.mul_right (f' := fun y => f (Φ y)) hcχ
  · intro x hx
    exact (hloc x hx).self_of_nhds
  · intro x hx
    rw [(hloc x hx).gradient_eq]
    exact gradient_comp_eq_adjoint_fderiv (X := Φ) (f := f)
      ((hf.differentiable one_ne_zero) (Φ x))
      ((hΦ.differentiableOn one_ne_zero).differentiableAt (hO'.mem_nhds (hKO hx)))

open PaperFormalization.Sobolev in
/-- An ambient `C¹` compactly supported function defines an `H¹` element. -/
theorem exists_h1_of_contDiff {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ V : h1_subspace Ω,
      (V.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] g ∧
      (V.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient g := by
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hg.continuous_fderiv one_ne_zero)
  have hgrad_c : HasCompactSupport (gradient g) :=
    (hgc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have h1 : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).restrict _
  have h2 : MemLp (gradient g) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_c).restrict _
  refine ⟨⟨WithLp.toLp 2 (h1.toLp g, h2.toLp (gradient g)), ?_⟩, h1.coeFn_toLp, h2.coeFn_toLp⟩
  change has_weak_gradient_on Ω (h1.toLp g) (h2.toLp (gradient g))
  exact (has_weak_gradient_on_congr_ae h1.coeFn_toLp h2.coeFn_toLp).mpr
    (has_weak_gradient_on_gradient_of_contDiff Ω hg)


open PaperFormalization.Sobolev in
/-- The first component of an `H¹` element is `1`-Lipschitz. -/
theorem dist_fst_le {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v u : h1_subspace Ω) : dist v.val.fst u.val.fst ≤ dist v u := by
  have h := dist_sq_h1_subspace_components v u
  nlinarith [sq_nonneg (dist v.val.snd u.val.snd), dist_nonneg (x := v) (y := u),
    dist_nonneg (x := v.val.fst) (y := u.val.fst)]

/-- Real arithmetic behind the `H¹` distance bound. -/
theorem real_combine {a a1 a2 b b1 b2 c L : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb : 0 ≤ b) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hs : a ^ 2 = a1 ^ 2 + a2 ^ 2) (ht : b ^ 2 = b1 ^ 2 + b2 ^ 2)
    (h1 : a1 ≤ 1 * (c * b1)) (h2 : a2 ≤ L * (c * b2)) : a ≤ (1 + L) * c * b := by
  have hK : 0 ≤ (1 + L) * c := mul_nonneg (by linarith) hc
  have e1 : a1 ≤ (1 + L) * c * b1 := by nlinarith [mul_nonneg (mul_nonneg hL hc) hb1]
  have e2 : a2 ≤ (1 + L) * c * b2 := by nlinarith [mul_nonneg hc hb2]
  have q1 := pow_le_pow_left₀ ha1 e1 2
  have q2 := pow_le_pow_left₀ ha2 e2 2
  have hsq : a ^ 2 ≤ ((1 + L) * c * b) ^ 2 := by
    rw [hs, mul_pow, ht]
    rw [mul_pow] at q1 q2
    nlinarith
  exact (pow_le_pow_iff_left₀ ha (mul_nonneg hK hb) two_ne_zero).mp hsq

open PaperFormalization.Sobolev in
/-- Distance bound for pullbacks of two `H¹` elements. -/
theorem dist_pullback_le {n : ℕ} {W W' : O n} {Φ : E n → E n}
    (hΦm : AEMeasurable Φ (volume.restrict (W' : Set (E n)))) {C : ℝ≥0}
    (hmap : Measure.map Φ (volume.restrict (W' : Set (E n))) ≤
      (C : ℝ≥0∞) • volume.restrict (W : Set (E n)))
    {L : ℝ} (hL : 0 ≤ L) (M : E n → (E n →L[ℝ] E n))
    (hM : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), ‖M x‖ ≤ L)
    {w₁ w₂ : h1_subspace W} {V₁ V₂ : h1_subspace W'}
    (h1f : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), V₁.val.fst x = w₁.val.fst (Φ x))
    (h2f : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), V₂.val.fst x = w₂.val.fst (Φ x))
    (h1s : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), V₁.val.snd x = M x (w₁.val.snd (Φ x)))
    (h2s : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), V₂.val.snd x = M x (w₂.val.snd (Φ x))) :
    dist V₁ V₂ ≤ (1 + L) * (((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist w₁ w₂ := by
  have e1 : dist V₁.val.fst V₂.val.fst ≤
      1 * ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist w₁.val.fst w₂.val.fst) :=
    dist_le_of_comp hΦm hmap zero_le_one _ _ _ _ (by
      filter_upwards [h1f, h2f] with x h1 h2
      rw [one_mul]
      exact le_of_eq (congrArg norm (congrArg₂ (fun a b : ℝ => a - b) h1 h2)))
  have e2 : dist V₁.val.snd V₂.val.snd ≤
      L * ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist w₁.val.snd w₂.val.snd) :=
    dist_le_of_comp hΦm hmap hL _ _ _ _ (by
      filter_upwards [h1s, h2s, hM] with x h1 h2 h3
      have h4 : V₁.val.snd x - V₂.val.snd x = M x (w₁.val.snd (Φ x) - w₂.val.snd (Φ x)) :=
        (congrArg₂ (fun a b : E n => a - b) h1 h2).trans (map_sub (M x) _ _).symm
      calc ‖V₁.val.snd x - V₂.val.snd x‖
          = ‖M x (w₁.val.snd (Φ x) - w₂.val.snd (Φ x))‖ := congrArg norm h4
        _ ≤ ‖M x‖ * ‖w₁.val.snd (Φ x) - w₂.val.snd (Φ x)‖ := (M x).le_opNorm _
        _ ≤ L * ‖w₁.val.snd (Φ x) - w₂.val.snd (Φ x)‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  exact real_combine hL ENNReal.toReal_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    dist_nonneg dist_nonneg (dist_sq_h1_subspace_components V₁ V₂)
    (dist_sq_h1_subspace_components w₁ w₂) e1 e2

/-- A sequence whose distances are controlled by those of a Cauchy sequence is Cauchy. -/
theorem cauchySeq_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a : ℕ → X} {b : ℕ → Y} {K : ℝ} (hK : 0 ≤ K) (hb : CauchySeq b)
    (h : ∀ k m, dist (a k) (a m) ≤ K * dist (b k) (b m)) : CauchySeq a := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hpos : 0 < K + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hb (ε / (K + 1)) (div_pos hε hpos)
  refine ⟨N, fun k hk => ?_⟩
  calc dist (a k) (a N) ≤ K * dist (b k) (b N) := h k N
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (hN k hk).le hK
    _ = ε * (K / (K + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (lt_add_one K)) hε
    _ = ε := mul_one ε

open PaperFormalization.Sobolev in
/-- Abstract convergence of pullbacks: if `V k` is the pullback of `w k → u` (values and
gradients through a bounded field `M`), then `V k → U` whenever `U` is the pullback of `u`. -/
theorem tendsto_of_pullback {n : ℕ} {W W' : O n} {Φ : E n → E n}
    (hΦm : AEMeasurable Φ (volume.restrict (W' : Set (E n)))) {C : ℝ≥0}
    (hmap : Measure.map Φ (volume.restrict (W' : Set (E n))) ≤
      (C : ℝ≥0∞) • volume.restrict (W : Set (E n)))
    {L : ℝ} (hL : 0 ≤ L) (M : E n → (E n →L[ℝ] E n))
    (hM : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), ‖M x‖ ≤ L)
    {w : ℕ → h1_subspace W} {u : h1_subspace W} (hw : Tendsto w atTop (𝓝 u))
    {V : ℕ → h1_subspace W'} {U : h1_subspace W'}
    (hVfst : ∀ k, ∀ᵐ x ∂volume.restrict (W' : Set (E n)),
      (V k).val.fst x = (w k).val.fst (Φ x))
    (hVsnd : ∀ k, ∀ᵐ x ∂volume.restrict (W' : Set (E n)),
      (V k).val.snd x = M x ((w k).val.snd (Φ x)))
    (hU : ∀ᵐ x ∂volume.restrict (W' : Set (E n)), U.val.fst x = u.val.fst (Φ x)) :
    Tendsto V atTop (𝓝 U) := by
  have hcauchy : CauchySeq V := cauchySeq_of_dist_le
    (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hw.cauchySeq
    (fun k m => dist_pullback_le hΦm hmap hL M hM (hVfst k) (hVfst m) (hVsnd k) (hVsnd m))
  obtain ⟨V₀, hV₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfst1 : Tendsto (fun k => (V k).val.fst) atTop (𝓝 V₀.val.fst) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => dist_fst_le (V k) V₀)
      (tendsto_iff_dist_tendsto_zero.mp hV₀)
  have hfst2 : Tendsto (fun k => (V k).val.fst) atTop (𝓝 U.val.fst) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb (k : ℕ) : dist (V k).val.fst U.val.fst ≤
        1 * ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * dist (w k).val.fst u.val.fst) :=
      dist_le_of_comp hΦm hmap zero_le_one _ _ _ _ (by
        filter_upwards [hVfst k, hU] with x h1 h2
        rw [one_mul]
        exact le_of_eq (congrArg norm (congrArg₂ (fun a b : ℝ => a - b) h1 h2)))
    have h' : Tendsto (fun k => dist (w k).val.fst u.val.fst) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun k => dist_fst_le _ _)
        (tendsto_iff_dist_tendsto_zero.mp hw)
    have h0 := (h'.const_mul ((((C : ℝ≥0∞)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)).const_mul 1
    rw [mul_zero, mul_zero] at h0
    exact squeeze_zero (fun _ => dist_nonneg) hb h0
  have hVU : V₀ = U := injective_fst_weak_gradient_lp_pair (tendsto_nhds_unique hfst1 hfst2)
  rw [← hVU]
  exact hV₀

end PaperFormalization.Internal.GT836TraceChart

end
