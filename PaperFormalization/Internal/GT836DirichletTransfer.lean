module

public import PaperFormalization.Internal.GT836DirichletWeak
public import PaperFormalization.Internal.GT836DirichletCoeff
public import PaperFormalization.Internal.GT836DirichletChartDeriv
public import PaperFormalization.Internal.GT836DirichletChartPackage
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Outer Dirichlet estimate, Step 4 (transfer back): `C^β` bound of `Dχ` and a.e. transport along `χ`

`fderiv_chartInv_sub_le`: `Dχ ∘ Ψ` is `β`-Hölder on `B(0,3)`; `chartInv_fderiv_holderSeminorm_le`: the `Nχ`
input of the composition bound on any `S ⊆ U₀` with `χ(S) ⊆ B(0,3)`; `ae_comp_of_left_inv`: a.e. identities on `W*` transport
to `S` along `χ` (null sets pulled back through the differentiable `Ψ`); `c1beta_le_of_jet`: the gt_core jet
bound in the `section2C1BetaNorm` format; `step4_representative`: `v = V ∘ χ + F` is `C¹` on `S` and `= u`
a.e. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- Hölder continuity of `Dχ ∘ Ψ` on `B(0, 3)`:
`‖Dχ(Ψ z) − Dχ(Ψ z')‖ ≤ L² · s M (s |z − z'|)^β` (`L = 2 s (M + 1) + 3 / s`). -/
theorem fderiv_chartInv_sub_le {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    {z z' : E n} (hz : z ∈ Metric.ball (0 : E n) 3) (hz' : z' ∈ Metric.ball (0 : E n) 3) :
    ‖fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z) -
        fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z')‖ ≤
      (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * (s * dist z z') ^ (β : ℝ))) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hχC := chartInv_contDiffOn a Q K b (s := s) (M := M) hbC
  have hU := chart_mem_U0 a Q K b (M := M) hs hs3 hz
  have hU' := chart_mem_U0 a Q K b (M := M) hs hs3 hz'
  have hΨd : DifferentiableAt ℝ (chart a Q K b s M) z :=
    (hpk.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hχd : DifferentiableAt ℝ (chartInv a Q K b s M) (chart a Q K b s M z) :=
    (hχC.contDiffAt ((isOpen_U0 a Q r).mem_nhds hU)).differentiableAt one_ne_zero
  have hNP := fderiv_inv_comp_of_open (Y := Set.univ) isOpen_univ
    (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y) (Set.mem_univ z) hΨd hχd
  have hPN' := fderiv_comp_inv_of_open Metric.isOpen_ball (isOpen_U0 a Q r) hpk.1 hχC
    (fun w hw => chart_mem_U0 a Q K b hs hs3 hw) (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y)
    (fun x _ => chart_chartInv a Q K b hs.ne' hM1 x) hz'
  exact (inv_sub_norm_le _ _ _ _ hNP hPN' (hpk.2.2.2 _ hU) (hpk.2.2.2 _ hU')).trans
    (mul_le_mul_of_nonneg_left (fderiv_chart_sub_le a Q K b β hs hM.le hs3 hbC hHol hz hz')
      (sq_nonneg _))

/-- `C^β` seminorm of `Dχ` on a set `S` that `χ` maps into `B(0, 3)` (Step 4, the `Nχ` input of the composition bound):
`[Dχ]_{β,S} ≤ L² s M 3^β`. -/
theorem chartInv_fderiv_holderSeminorm_le {n : ℕ} (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    {S : Set (E n)} (hSU : S ⊆ {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r})
    (hS3 : Set.MapsTo (chartInv a Q K b s M) S (Metric.ball (0 : E n) 3)) :
    Section3.section3HolderSeminorm β S (fderiv ℝ (chartInv a Q K b s M)) ≤
      ENNReal.ofReal ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ)))) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hC : 0 ≤ (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ))) := by positivity
  have hlip := chartInv_lipschitz a Q K b (M := M) hs hM hbL
  refine (section3HolderSeminorm_le_iff_all_pairs β S _ _ hC).2 fun x y => ?_
  have hx := chart_chartInv a Q K b (M := M) hs.ne' hM1 x.1
  have hy := chart_chartInv a Q K b (M := M) hs.ne' hM1 y.1
  have h1 := fderiv_chartInv_sub_le a Q K b β hs hM hs3 hbC hbL hHol (hS3 x.2) (hS3 y.2)
  rw [hx, hy] at h1
  have hd : dist (chartInv a Q K b s M x.1) (chartInv a Q K b s M y.1) ≤ 3 / s * dist x.1 y.1 := by
    have h := hlip.dist_le_mul x.1 (hSU x.2) y.1 (hSU y.2)
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  have hd' : s * dist (chartInv a Q K b s M x.1) (chartInv a Q K b s M y.1) ≤ 3 * dist x.1 y.1 := by
    have := mul_le_mul_of_nonneg_left hd hs.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hs.ne'] at this
  have h2 : ‖fderiv ℝ (chartInv a Q K b s M) x.1 - fderiv ℝ (chartInv a Q K b s M) y.1‖ ≤
      (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ))) * dist x.1 y.1 ^ (β : ℝ) := by
    refine h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd' (NNReal.coe_nonneg β))
        hM.le) hs.le) (sq_nonneg _)) ?_)
    rw [Real.mul_rpow (by norm_num) dist_nonneg]
    ring
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β),
    ← ENNReal.ofReal_mul hC, Subtype.dist_eq, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal h2

/-- Null sets pulled back through `χ`: if `χ` maps `S` into `H`, `Ψ ∘ χ = id` on `S` and `Ψ` is
differentiable on `H`, then a.e. identities on `H` transport to `S` along `χ`. -/
theorem ae_comp_of_left_inv {n : ℕ} {S H : Set (E n)} (hSm : MeasurableSet S)
    (hHm : MeasurableSet H) {Ψ χ : E n → E n} (hmaps : Set.MapsTo χ S H)
    (hΨχ : ∀ x ∈ S, Ψ (χ x) = x) (hΨd : DifferentiableOn ℝ Ψ H) {g g' : E n → ℝ}
    (h : g =ᵐ[volume.restrict H] g') :
    (fun x => g (χ x)) =ᵐ[volume.restrict S] (fun x => g' (χ x)) := by
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' hSm]
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' hHm] at h
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hΨd.mono (Set.inter_subset_right : {z | ¬g z = g' z} ∩ H ⊆ H)) h
  refine measure_mono_null ?_ hnull
  rintro x ⟨hx, hxS⟩
  exact ⟨χ x, ⟨hx, hmaps hxS⟩, hΨχ x hxS⟩

/-- `‖w‖ ≤ Σᵢ |wᵢ|` in `ℓ²`. -/
theorem norm_le_sum_abs_coord {n : ℕ} (w : E n) : ‖w‖ ≤ ∑ i, |w i| := by
  have hw : w = ∑ i, w i • (EuclideanSpace.single i (1 : ℝ) : E n) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hw]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- Jet bound to the `section2C1BetaNorm` format: if `v` has derivative `⟨Dv x, ·⟩` on `S`, then
`‖v‖_{C¹,β(S)} ≤ sup |v| + Σᵢ sup |Dv_i| + Σᵢ [Dv_i]_β`. -/
theorem c1beta_le_of_jet {n : ℕ} (β : ℝ≥0) {S : Set (E n)} (v : E n → ℝ) (Dv : E n → E n)
    (hv : ∀ x ∈ S, HasFDerivAt v (innerSL ℝ (Dv x)) x)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ v x) :
    Section2.section2C1BetaNorm β S ⟨v, hd⟩ ≤
      (⨆ x : S, ENNReal.ofReal |v x|) + ∑ i, (⨆ x : S, ENNReal.ofReal |Dv x i|) +
        ∑ i, eHolderNorm β (fun x : S => Dv x i) := by
  have hfd : ∀ x : S, fderiv ℝ v x = innerSL ℝ (Dv x) := fun x => (hv x.1 x.2).fderiv
  unfold Section2.section2C1BetaNorm Section3.section3SupNorm Section3.section3HolderSeminorm
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
  · simp only [Real.norm_eq_abs]
  · refine iSup_le fun x => ?_
    rw [hfd x, innerSL_apply_norm]
    calc ENNReal.ofReal ‖Dv x‖ ≤ ENNReal.ofReal (∑ i, |Dv x i|) :=
          ENNReal.ofReal_le_ofReal (norm_le_sum_abs_coord _)
      _ = ∑ i, ENNReal.ofReal |Dv x i| := ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)
      _ ≤ ∑ i, ⨆ x : S, ENNReal.ofReal |Dv x i| :=
          Finset.sum_le_sum fun i _ => le_iSup (fun x : S => ENNReal.ofReal |Dv x i|) x
  · by_cases htop : ∀ i, eHolderNorm β (fun x : S => Dv x i) ≠ ⊤
    · have hH : ∀ i, HolderWith (nnHolderNorm β (fun x : S => Dv x i)) β (fun x : S => Dv x i) :=
        fun i => (eHolderNorm_ne_top.1 (htop i)).holderWith
      have hF : HolderWith (∑ i, nnHolderNorm β (fun x : S => Dv x i)) β
          (fun x : S => fderiv ℝ v x) := by
        intro x y
        dsimp only
        rw [hfd x, hfd y, edist_dist, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, dist_eq_norm,
          ← map_sub, innerSL_apply_norm]
        calc ENNReal.ofReal ‖Dv x - Dv y‖ ≤ ENNReal.ofReal (∑ i, |Dv x i - Dv y i|) :=
              ENNReal.ofReal_le_ofReal ((norm_le_sum_abs_coord _).trans (le_of_eq
                (Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply])))
          _ = ∑ i, edist (Dv x i) (Dv y i) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [edist_dist, Real.dist_eq]
          _ ≤ ∑ i, (nnHolderNorm β (fun x : S => Dv x i) : ℝ≥0∞) * edist x y ^ (β : ℝ) :=
              Finset.sum_le_sum fun i _ => hH i x y
      calc eHolderNorm β (fun x : S => fderiv ℝ v x)
          ≤ ((∑ i, nnHolderNorm β (fun x : S => Dv x i) : ℝ≥0) : ℝ≥0∞) := hF.eHolderNorm_le
        _ = ∑ i, eHolderNorm β (fun x : S => Dv x i) := by
          rw [ENNReal.ofNNReal_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (eHolderNorm_ne_top.1 (htop i)).coe_nnHolderNorm_eq_eHolderNorm
    · push_neg at htop
      have : ∑ i, eHolderNorm β (fun x : S => Dv x i) = ⊤ :=
        ENNReal.sum_eq_top.2 ⟨htop.choose, Finset.mem_univ _, htop.choose_spec⟩
      rw [this]
      exact le_top

/-- Step 4 (the representative on `S`): `v = V ∘ χ + F` is `C¹` on the open set `S` and equals `u`
a.e. on `S`, given `V = u ∘ Ψ − Ê` a.e. on `W*`, `χ(S) ⊆ W*`, `Ψ ∘ χ = id` on `S` and `Ê ∘ χ = F` on `S`. -/
theorem step4_representative {n : ℕ} (H : TopologicalSpace.Opens (E n)) {S U₀ : Set (E n)}
    (hSo : IsOpen S) (hU₀ : IsOpen U₀) (hSU : S ⊆ U₀) {Ψ χ : E n → E n}
    (hχC : ContDiffOn ℝ 1 χ U₀) (hmaps : Set.MapsTo χ S (H : Set (E n)))
    (hΨχ : ∀ x ∈ S, Ψ (χ x) = x) (hΨd : DifferentiableOn ℝ Ψ (H : Set (E n)))
    {V : E n → ℝ} {Dv : E n → E n} (hVC : ContDiffOn ℝ 1 V (H : Set (E n)))
    (hVd : ∀ x ∈ (H : Set (E n)), HasFDerivAt V (innerSL ℝ (Dv x)) x)
    {F : E n → ℝ} (hF : ContDiff ℝ 1 F) {Ê u0 : E n → ℝ} (hÊ : ∀ x ∈ S, Ê (χ x) = F x)
    (hV : V =ᵐ[volume.restrict (H : Set (E n))] fun z => u0 (Ψ z) - Ê z) :
    (∀ x ∈ S, DifferentiableAt ℝ (fun x => V (χ x) + F x) x) ∧
      ContDiffOn ℝ 1 (fun x => V (χ x) + F x) S ∧
      (fun x => V (χ x) + F x) =ᵐ[volume.restrict S] u0 := by
  refine ⟨fun x hx => ?_, (hVC.comp (hχC.mono hSU) hmaps).add hF.contDiffOn, ?_⟩
  · have hχd : DifferentiableAt ℝ χ x :=
      (hχC.contDiffAt (hU₀.mem_nhds (hSU hx))).differentiableAt one_ne_zero
    exact ((hVd (χ x) (hmaps hx)).differentiableAt.comp x hχd).add
      ((hF.differentiable one_ne_zero) x)
  · have h1 := ae_comp_of_left_inv hSo.measurableSet H.isOpen.measurableSet hmaps hΨχ hΨd hV
    filter_upwards [h1, ae_restrict_mem hSo.measurableSet] with x h hx
    rw [h, hΨχ x hx, hÊ x hx]
    ring

end PaperFormalization.Internal.GT836V11

end
