module

public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Outer Dirichlet estimate, chart derivative: explicit formula and Hölder continuity

`DΨ(z) v = Q⁻¹(s Y(v), Db(s Y z)(s Y(v)) + s (M + 1) τ(v))`; the difference of two chart derivatives is
normal-valued with norm `≤ s ‖Db(s Y z) − Db(s Y z')‖`, hence `β`-Hölder on `B(0,3)` when `[Db]_β ≤ M`;
inverses of nearby operators. -/

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- The frame-to-space linear isometry `p ↦ Q⁻¹ (toLp p)` as a continuous linear map. -/
noncomputable def frameCLM {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) :
    E (n - 1) × ℝ →L[ℝ] E n :=
  Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).symm.toContinuousLinearMap

/-- The derivative of the chart at `z`:
`v ↦ Q⁻¹(s Y(v), Db(s Y z)(s Y(v)) + s (M + 1) τ(v))`, `(Y(v), τ(v)) = K⁻¹ v`. -/
noncomputable def chartDeriv {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z : E n) :
    E n →L[ℝ] E n :=
  (frameCLM Q).comp
    ((s • (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap).prod
      ((fderiv ℝ b (s • (K.symm z).fst)).comp
          (s • (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
            K.symm.toContinuousLinearEquiv.toContinuousLinearMap) +
        (s * (M + 1)) • (WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp
          K.symm.toContinuousLinearEquiv.toContinuousLinearMap))

/-- The chart has derivative `chartDeriv` wherever `b` is differentiable at `s Y(z)`. -/
theorem hasFDerivAt_chart {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z : E n)
    (hb : DifferentiableAt ℝ b (s • (K.symm z).fst)) :
    HasFDerivAt (chart a Q K b s M) (chartDeriv Q K b s M z) z := by
  have hfst : HasFDerivAt (fun z : E n => (K.symm z).fst)
      ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
  have hsnd : HasFDerivAt (fun z : E n => (K.symm z).snd)
      ((WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    ((WithLp.sndL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
  have hY := hfst.const_smul s
  have hbY := hb.hasFDerivAt.comp z hY
  have ht := hbY.add (hsnd.const_mul (s * (M + 1)))
  have hpair := hY.prodMk ht
  exact ((frameCLM Q).hasFDerivAt.comp z hpair).const_add a

/-- Explicit value of the chart derivative. -/
theorem chartDeriv_apply {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z v : E n) :
    chartDeriv Q K b s M z v = Q.symm (WithLp.toLp 2 (s • (K.symm v).fst,
      fderiv ℝ b (s • (K.symm z).fst) (s • (K.symm v).fst) + s * (M + 1) * (K.symm v).snd)) :=
  rfl

/-- The difference of two chart derivatives is normal-valued:
`(DΨ(z) − DΨ(z')) v = Q⁻¹(0, (Db(s Y z) − Db(s Y z'))(s Y(v)))`. -/
theorem chartDeriv_sub_apply {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z z' v : E n) :
    (chartDeriv Q K b s M z - chartDeriv Q K b s M z') v =
      Q.symm (WithLp.toLp 2 ((0 : E (n - 1)),
        (fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst))
          (s • (K.symm v).fst))) := by
  rw [ContinuousLinearMap.sub_apply, chartDeriv_apply, chartDeriv_apply, ← map_sub,
    ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, add_sub_add_right_eq_sub,
    ← ContinuousLinearMap.sub_apply]

/-- Lipschitz dependence of the chart derivative on `Db`:
`‖DΨ(z) − DΨ(z')‖ ≤ s ‖Db(s Y z) − Db(s Y z')‖`. -/
theorem chartDeriv_sub_norm_le {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s : ℝ} (M : ℝ) (hs : 0 ≤ s)
    (z z' : E n) :
    ‖chartDeriv Q K b s M z - chartDeriv Q K b s M z'‖ ≤
      s * ‖fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set D := fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst) with hD
  rw [chartDeriv_sub_apply, ← hD, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq (norm_nonneg _)]
  calc ‖D (s • (K.symm v).fst)‖ ≤ ‖D‖ * ‖s • (K.symm v).fst‖ := D.le_opNorm _
    _ = ‖D‖ * (s * ‖(K.symm v).fst‖) := by rw [norm_smul, Real.norm_of_nonneg hs]
    _ ≤ ‖D‖ * (s * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hs) (norm_nonneg _)
        exact (WithLp.norm_fst_le (x := K.symm v)).trans (K.symm.norm_map v).le
    _ = s * ‖D‖ * ‖v‖ := by ring

/-- Pointwise form of a Hölder seminorm bound. -/
theorem norm_sub_le_of_holderSeminorm {d : ℕ} {F : Type*} [NormedAddCommGroup F] (β : ℝ≥0)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {M : ℝ}
    (hM : 0 ≤ M) (h : Section3.section3HolderSeminorm β S f ≤ ENNReal.ofReal M)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ) := by
  have h2 := (section3HolderSeminorm_le_iff_all_pairs β S f M hM).1 h ⟨x, hx⟩ ⟨y, hy⟩
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β),
    ← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [← dist_eq_norm]
  exact h2

/-- Hölder continuity of the chart derivative on `B(0, 3)`:
`‖DΨ(z) − DΨ(z')‖ ≤ s · M (s |z − z'|)^β` when `[Db]_β ≤ M` on `B(0, r)` and `3 s ≤ r`. -/
theorem fderiv_chart_sub_le {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 ≤ M) (hs3 : s * 3 ≤ r) (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    {z z' : E n} (hz : z ∈ Metric.ball (0 : E n) 3) (hz' : z' ∈ Metric.ball (0 : E n) 3) :
    ‖fderiv ℝ (chart a Q K b s M) z - fderiv ℝ (chart a Q K b s M) z'‖ ≤
      s * (M * (s * dist z z') ^ (β : ℝ)) := by
  have hY : ∀ w ∈ Metric.ball (0 : E n) 3, s • (K.symm w).fst ∈ Metric.ball (0 : E (n - 1)) r := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖(K.symm w).fst‖ ≤ s * ‖w‖ :=
          mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le (x := K.symm w)).trans
            (K.symm.norm_map w).le) hs.le
      _ < s * 3 := mul_lt_mul_of_pos_left hw hs
      _ ≤ r := hs3
  have hd : ∀ w ∈ Metric.ball (0 : E n) 3, DifferentiableAt ℝ b (s • (K.symm w).fst) :=
    fun w hw => (hbC.contDiffAt (Metric.isOpen_ball.mem_nhds (hY w hw))).differentiableAt
      one_ne_zero
  rw [(hasFDerivAt_chart a Q K b s M z (hd z hz)).fderiv,
    (hasFDerivAt_chart a Q K b s M z' (hd z' hz')).fderiv]
  refine (chartDeriv_sub_norm_le Q K b M hs.le z z').trans (mul_le_mul_of_nonneg_left ?_ hs.le)
  refine (norm_sub_le_of_holderSeminorm β hM hHol (hY z hz) (hY z' hz')).trans
    (mul_le_mul_of_nonneg_left ?_ hM)
  refine Real.rpow_le_rpow dist_nonneg ?_ (NNReal.coe_nonneg β)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, dist_eq_norm]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  calc ‖(K.symm z).fst - (K.symm z').fst‖ = ‖(K.symm (z - z')).fst‖ := by
        rw [map_sub, WithLp.sub_fst]
    _ ≤ ‖K.symm (z - z')‖ := WithLp.norm_fst_le (x := K.symm (z - z'))
    _ = ‖z - z'‖ := K.symm.norm_map _

/-- Inverses of nearby operators: `‖N − N'‖ ≤ L² ‖P − P'‖` when `N P = id`, `P' N' = id`,
`‖N‖, ‖N'‖ ≤ L`. -/
theorem inv_sub_norm_le {n : ℕ} (P P' N N' : E n →L[ℝ] E n)
    (hNP : N.comp P = ContinuousLinearMap.id ℝ (E n))
    (hPN' : P'.comp N' = ContinuousLinearMap.id ℝ (E n)) {L : ℝ}
    (hN : ‖N‖ ≤ L) (hN' : ‖N'‖ ≤ L) :
    ‖N - N'‖ ≤ L ^ 2 * ‖P - P'‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hN
  have e : N - N' = N.comp ((P' - P).comp N') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hPN',
      ← ContinuousLinearMap.comp_assoc, hNP, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  rw [e]
  calc ‖N.comp ((P' - P).comp N')‖ ≤ ‖N‖ * (‖P' - P‖ * ‖N'‖) :=
        (N.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((P' - P).opNorm_comp_le N')
          (norm_nonneg _))
    _ ≤ L * (‖P - P'‖ * L) := by
        rw [norm_sub_rev]
        exact mul_le_mul hN (mul_le_mul_of_nonneg_left hN' (norm_nonneg _))
          (by positivity) hL
    _ = L ^ 2 * ‖P - P'‖ := by ring

end PaperFormalization.Internal.GT836V11

end
