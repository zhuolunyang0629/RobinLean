module

public import PaperFormalization.Internal.GT836DirichletChartDeriv
public import PaperFormalization.Internal.GT836DirichletChartPackage
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Data bounds for the outer Dirichlet estimate: pointwise bounds of the lifted gradient and of `f_i = −Σₖ A_ik g_k`

`‖∇F‖ ≤ NF`, `[∇F]_β ≤ NF` from `section2C1BetaNorm β univ F`; sup and Hölder bounds of
`g = DΨᵀ ∇F ∘ Ψ` on `B(0,3)`; the product rule for `f_i`; continuity of the data vector; the `ℓ¹` bound of the
Euclidean norm and the vector-valued pointwise-to-`C^β` conversion. -/

set_option autoImplicit false

public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- Pointwise bounds of `∇F` from the global `C¹,β` quantity `NF < ⊤`. -/
theorem gradient_bounds_of_c1beta {n : ℕ} (β : ℝ≥0) (F : E n → ℝ)
    (hd : ∀ x ∈ (Set.univ : Set (E n)), DifferentiableAt ℝ F x)
    (hNF : Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩ < ⊤) :
    (∀ x, ‖gradient F x‖ ≤ (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal) ∧
    (∀ x y, ‖gradient F x - gradient F y‖ ≤
      (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal * dist x y ^ (β : ℝ)) := by
  have htop : Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩ ≠ ⊤ := hNF.ne
  have hsup : Section3.section3SupNorm Set.univ (fderiv ℝ F) ≤
      Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩ :=
    le_add_right (le_add_left le_rfl)
  have hhol : Section3.section3HolderSeminorm β Set.univ (fderiv ℝ F) ≤
      ENNReal.ofReal (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal := by
    rw [ENNReal.ofReal_toReal htop]
    exact le_add_left le_rfl
  have hgn : ∀ x, ‖gradient F x‖ = ‖fderiv ℝ F x‖ := fun x => by
    rw [gradient, LinearIsometryEquiv.norm_map]
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hgn]
    have h1 : ENNReal.ofReal ‖fderiv ℝ F x‖ ≤ Section3.section3SupNorm Set.univ (fderiv ℝ F) :=
      le_iSup (fun y : (Set.univ : Set (E n)) => ENNReal.ofReal ‖fderiv ℝ F y‖) ⟨x, trivial⟩
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (h1.trans hsup)
  · have h2 := norm_sub_le_of_holderSeminorm β ENNReal.toReal_nonneg hhol (Set.mem_univ x)
      (Set.mem_univ y)
    rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h2

/-- Bounds of the lifted gradient `g(z) = DΨ(z)ᵀ ∇F(Ψ z)` on `B(0, 3)` (data part). -/
theorem lift_gradient_bounds {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (F : E n → ℝ) {NF : ℝ} (hNF0 : 0 ≤ NF) (hFs : ∀ x, ‖gradient F x‖ ≤ NF)
    (hFh : ∀ x y, ‖gradient F x - gradient F y‖ ≤ NF * dist x y ^ (β : ℝ))
    {z z' : E n} (hz : z ∈ Metric.ball (0 : E n) 3) (hz' : z' ∈ Metric.ball (0 : E n) 3) :
    ‖ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z)
        (gradient F (chart a Q K b s M z))‖ ≤ (2 * s * (M + 1) + 3 / s) * NF ∧
    ‖ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z)
          (gradient F (chart a Q K b s M z)) -
        ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z')
          (gradient F (chart a Q K b s M z'))‖ ≤
      s * (M * (s * dist z z') ^ (β : ℝ)) * NF +
        (2 * s * (M + 1) + 3 / s) * (NF * ((2 * s * (M + 1) + 3 / s) * dist z z') ^ (β : ℝ)) := by
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hP := hpk.2.1 z hz
  have hP' := hpk.2.1 z' hz'
  have hadj : ∀ (T : E n →L[ℝ] E n) (v : E n),
      ‖ContinuousLinearMap.adjoint T v‖ ≤ ‖T‖ * ‖v‖ := fun T v => by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T]
    exact (ContinuousLinearMap.adjoint T).le_opNorm v
  refine ⟨(hadj _ _).trans (mul_le_mul hP (hFs _) (norm_nonneg _) hL0.le), ?_⟩
  set P := fderiv ℝ (chart a Q K b s M) z
  set P' := fderiv ℝ (chart a Q K b s M) z'
  set G := gradient F (chart a Q K b s M z)
  set G' := gradient F (chart a Q K b s M z')
  have e : ContinuousLinearMap.adjoint P G - ContinuousLinearMap.adjoint P' G' =
      ContinuousLinearMap.adjoint (P - P') G + ContinuousLinearMap.adjoint P' (G - G') := by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hlip : dist (chart a Q K b s M z) (chart a Q K b s M z') ≤
      (2 * s * (M + 1) + 3 / s) * dist z z' := by
    have h := (chart_lipschitz a Q K b hs hM hs3 hbL).dist_le_mul z hz z' hz'
    rw [Real.coe_toNNReal _ (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have : 0 ≤ 3 / s := by positivity
    linarith
  have hGG : ‖G - G'‖ ≤ NF * ((2 * s * (M + 1) + 3 / s) * dist z z') ^ (β : ℝ) :=
    (hFh _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hlip (NNReal.coe_nonneg β)) hNF0)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hadj _ _).trans (mul_le_mul (fderiv_chart_sub_le a Q K b β hs hM.le hs3 hbC hHol hz hz')
      (hFs _) (norm_nonneg _) (by positivity))
  · exact (hadj _ _).trans (mul_le_mul hP' hGG (norm_nonneg _) hL0.le)

/-- Pointwise sup and Hölder bounds of the data `f_i = −Σₖ A_ik g_k` from bounds of `A` and `g`. -/
theorem flux_data_pointwise {n : ℕ} {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (A : Fin n → Fin n → X → ℝ) (g : X → E n) {KA HA Kg Hg β : ℝ}
    (hA : ∀ x ∈ S, ∀ i k, |A i k x| ≤ KA)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ∀ i k, |A i k x - A i k y| ≤ HA * dist x y ^ β)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ Kg) (hgh : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ Hg * dist x y ^ β)
    (i : Fin n) :
    (∀ x ∈ S, |-∑ k, A i k x * g x k| ≤ n * (KA * Kg)) ∧
    (∀ x ∈ S, ∀ y ∈ S, |(-∑ k, A i k x * g x k) - (-∑ k, A i k y * g y k)| ≤
      n * (KA * Hg + Kg * HA) * dist x y ^ β) := by
  have hgk : ∀ x k, |g x k| ≤ ‖g x‖ := fun x k => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
  have hgk' : ∀ x y k, |g x k - g y k| ≤ ‖g x - g y‖ := fun x y k => by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]; exact PiLp.norm_apply_le _ _
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |A i k x * g x k| ≤ ∑ _k : Fin n, KA * Kg := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hA x hx i k) ((hgk x k).trans (hg x hx)) (abs_nonneg _)
            ((abs_nonneg _).trans (hA x hx i k))
      _ = n * (KA * Kg) := by simp
  · rw [neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |A i k x * g x k - A i k y * g y k|
        ≤ ∑ _k : Fin n, (KA * Hg + Kg * HA) * dist x y ^ β := by
          refine Finset.sum_le_sum fun k _ => ?_
          have e : A i k x * g x k - A i k y * g y k =
              A i k x * (g x k - g y k) + g y k * (A i k x - A i k y) := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 : |A i k x| * |g x k - g y k| ≤ KA * (Hg * dist x y ^ β) :=
            mul_le_mul (hA x hx i k) ((hgk' x y k).trans (hgh x hx y hy)) (abs_nonneg _)
              ((abs_nonneg _).trans (hA x hx i k))
          have h2 : |g y k| * |A i k x - A i k y| ≤ Kg * (HA * dist x y ^ β) :=
            mul_le_mul ((hgk y k).trans (hg y hy)) (hAh x hx y hy i k) (abs_nonneg _)
              ((norm_nonneg _).trans (hg y hy))
          calc |A i k x| * |g x k - g y k| + |g y k| * |A i k x - A i k y|
              ≤ KA * (Hg * dist x y ^ β) + Kg * (HA * dist x y ^ β) := add_le_add h1 h2
            _ = (KA * Hg + Kg * HA) * dist x y ^ β := by ring
      _ = n * (KA * Hg + Kg * HA) * dist x y ^ β := by simp; ring

/-- Continuity of the data vector `x ↦ (−Σₖ A_ik(x) g_k(x))ᵢ` on `S`. -/
theorem data_continuousOn {n : ℕ} {S : Set (E n)} (A : Fin n → Fin n → E n → ℝ) (g : E n → E n)
    (hA : ∀ i k, ContinuousOn (A i k) S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => (WithLp.toLp 2 (fun i => -∑ k, A i k x * g x k) : E n)) S := by
  have hgk : ∀ k, ContinuousOn (fun x => g x k) S := fun k =>
    (PiLp.continuous_apply 2 _ k).comp_continuousOn hg
  have hpi : ContinuousOn (fun x => fun i => -∑ k, A i k x * g x k) S :=
    continuousOn_pi.2 fun i => (continuousOn_finsetSum _ fun k _ => (hA i k).mul (hgk k)).neg
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn hpi

/-- `‖(c₁, …, cₙ)‖ ≤ Σᵢ |cᵢ|` in `ℓ²`. -/
theorem norm_toLp_le_sum_abs {n : ℕ} (c : Fin n → ℝ) :
    ‖(WithLp.toLp 2 c : E n)‖ ≤ ∑ i, |c i| := by
  have hc : (WithLp.toLp 2 c : E n) = ∑ i, c i • (EuclideanSpace.single i (1 : ℝ) : E n) := by
    ext j
    simp [Pi.single_apply]
  rw [hc]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- Vector-valued version of the pointwise-to-`C^β` conversion. -/
theorem vec_c0beta_le_of_pointwise {n : ℕ} (β : ℝ≥0) {S : Set (E n)} (v : E n → E n)
    {A Hc : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ Hc) (hsup : ∀ x ∈ S, ‖v x‖ ≤ A)
    (hhol : ∀ x ∈ S, ∀ y ∈ S, ‖v x - v y‖ ≤ Hc * dist x y ^ (β : ℝ)) :
    (⨆ x : S, ENNReal.ofReal ‖v x‖) + eHolderNorm β (fun x : S => v x) ≤
      ENNReal.ofReal (A + Hc) := by
  rw [ENNReal.ofReal_add hA hH]
  refine add_le_add (iSup_le fun x => ENNReal.ofReal_le_ofReal (hsup x.1 x.2)) ?_
  refine (section3HolderSeminorm_le_iff_all_pairs β S v Hc hH).2 ?_
  intro x y
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (v x) (v y)) ≤ ENNReal.ofReal (Hc * dist x y ^ (β : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by
          rw [dist_eq_norm, Subtype.dist_eq]
          exact hhol x.1 x.2 y.1 y.2)
    _ = ENNReal.ofReal Hc * ENNReal.ofReal (dist x y) ^ (β : ℝ) := by
        rw [ENNReal.ofReal_mul hH, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β)]

end PaperFormalization.Internal.GT836V11

end
