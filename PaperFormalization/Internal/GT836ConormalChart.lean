module

public import PaperFormalization.Internal.GT836ConormalChartCore
public import PaperFormalization.Internal.GT836NormalLiftC1Beta

/-! # The quantitative conormal chart (`gt836_conormal_chart`) -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_conormal_chart :
  ∀ (n : ℕ) (j : Fin n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ r M : ℝ, 0 < r → 0 < M →
  ∃ s L lam K : ℝ, 0 < s ∧ s < r ∧ 0 < L ∧ 0 < lam ∧ 0 < K ∧
  let E := EuclideanSpace ℝ (Fin n)
  let e : E := PiLp.single 2 j (1 : ℝ)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  let norm1 := fun (S : Set E) (f : E → E) =>
    (⨆ x : S, ENNReal.ofReal ‖f x‖) +
    (⨆ x : S, ENNReal.ofReal ‖fderiv ℝ f x‖) +
    eHolderNorm β (fun x : S => fderiv ℝ f x)
  let norm0 := fun (S : Set E) (f : E → ℝ) =>
    (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm β (fun x : S => f x)
  ∀ b : E → ℝ,
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball (0 : E) (4 * r)) →
  (∀ x ∈ Metric.ball (0 : E) (4 * r), b (P x) = b x) →
  ((⨆ x : Metric.ball (0 : E) (4 * r), ENNReal.ofReal |b x|) +
    (⨆ x : Metric.ball (0 : E) (4 * r), ENNReal.ofReal ‖fderiv ℝ b x‖) +
    eHolderNorm β (fun x : Metric.ball (0 : E) (4 * r) => fderiv ℝ b x) ≤
      ENNReal.ofReal M) →
  ∃ (D : TopologicalSpace.Opens E) (Ψ χ : E → E),
    Set.BijOn Ψ (Metric.ball (0 : E) s) (D : Set E) ∧
    (∀ y ∈ Metric.ball (0 : E) s, χ (Ψ y) = y) ∧
    (∀ x ∈ (D : Set E), Ψ (χ x) = x) ∧
    ContDiffOn ℝ 1 Ψ (Metric.ball (0 : E) s) ∧
    ContDiffOn ℝ 1 χ (D : Set E) ∧
    LipschitzOnWith (Real.toNNReal L) Ψ (Metric.ball (0 : E) s) ∧
    LipschitzOnWith (Real.toNNReal L) χ (D : Set E) ∧
    norm1 (Metric.ball (0 : E) s) Ψ ≤ ENNReal.ofReal L ∧
    norm1 (D : Set E) χ ≤ ENNReal.ofReal L ∧
    (∀ y ∈ Metric.ball (0 : E) s, P (Ψ y) ∈ Metric.ball (0 : E) (4 * r) ∧
      (0 < y j ↔ b (P (Ψ y)) < Ψ y j) ∧
      (y j = 0 ↔ Ψ y j = b (P (Ψ y)))) ∧
    (∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
      Ψ y = y + b y • e ∧ (fderiv ℝ Ψ y) e = e - gradient b y) ∧
    let A := fun i k y =>
      |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
        ∑ l : Fin n,
          ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
          ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k
    (∀ y ∈ Metric.ball (0 : E) s, ∀ ξ : E,
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, A i k y * ξ i * ξ k) ∧
    (∀ i k : Fin n, norm0 (Metric.ball (0 : E) s) (A i k) ≤ ENNReal.ofReal K) ∧
    (∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
      ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) := by
  intro n j β hβ hβ1 r M hr hM
  obtain ⟨C, hC, hlift⟩ := gt836_normal_lift n j β hβ hβ1 r hr
  dsimp only at hlift
  set Cw : ℝ := C * (2 * M) with hCwdef
  have hCw : 0 ≤ Cw := mul_nonneg hC.le (by linarith)
  set L₀ : ℝ := 1 + M + n * Cw with hL₀def
  set H : ℝ := M + n * Cw with hHdef
  have hnCw : 0 ≤ (n : ℝ) * Cw := mul_nonneg (Nat.cast_nonneg n) hCw
  have hL₀1 : 1 ≤ L₀ := by linarith
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨s, hs, hsr, hL₀s, hsmall1, hsmall2⟩ :=
    gt836_chart_constants hβ hr hM.le hL₀1 hH0
  set KK : ℝ := L₀ ^ n * (n * 2 ^ 2) + (n * L₀ ^ (n - 1) * H * (n * 2 ^ 2) +
      L₀ ^ n * (n * (2 * 2 * (4 * H)))) with hKKdef
  refine ⟨s, r + L₀ + 8 * H + 2, 1 / (2 ^ n * L₀ ^ 2), max KK 0 + 1, hs, hsr, by linarith,
    div_pos one_pos (mul_pos (pow_pos two_pos n) (pow_pos (by linarith) 2)),
    by linarith [le_max_right KK 0], ?_⟩
  dsimp only
  intro b hb0 hbC hbP hbN
  have hP : ∀ x : EuclideanSpace ℝ (Fin n),
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n)) =
        gt836_normalProjection n j x := by
    intro x
    ext i
    simp [gt836_normalProjection_apply]
  simp only [hP] at hbP
  have hbN1 : (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      ENNReal.ofReal ‖fderiv ℝ b x‖) ≤ ENNReal.ofReal M :=
    le_trans (le_trans le_add_self le_self_add) hbN
  have hbN2 : eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r) =>
      fderiv ℝ b x) ≤ ENNReal.ofReal M := le_trans le_add_self hbN
  have hbD : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r), ‖fderiv ℝ b x‖ ≤ M :=
    gt836_chart_le_of_iSup_le (g := fun x => ‖fderiv ℝ b x‖) hM.le hbN1
  have hbH : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      ‖fderiv ℝ b x - fderiv ℝ b x'‖ ≤ M * dist x x' ^ (β : ℝ) := by
    intro x hx x' hx'
    have h := gt836_chart_dist_le_of_eHolderNorm_le hM.le hbN2 x hx x' hx'
    rwa [dist_eq_norm] at h
  have hDc : ContinuousOn (fun x => fderiv ℝ b x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r)) :=
    hbC.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hT : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) | x j = 0} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r) := fun x hx =>
    Metric.ball_subset_ball (by linarith) hx.1
  have hex : ∀ i : Fin n, ∃ (wi : EuclideanSpace ℝ (Fin n) → ℝ)
      (hw : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, DifferentiableAt ℝ wi x),
      ContDiffOn ℝ 1 wi (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, x j = 0 → wi x = 0 ∧
        ∀ k : Fin n, fderiv ℝ wi x (PiLp.single 2 k (1 : ℝ)) =
          if k = j then -fderiv ℝ b x (PiLp.single 2 i (1 : ℝ)) else 0) ∧
      PaperFormalization.Section2.section2C1BetaNorm β
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ⟨wi, hw⟩ ≤ ENNReal.ofReal Cw := by
    intro i
    set hi : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => -fderiv ℝ b x (PiLp.single 2 i (1 : ℝ)) with hhi
    have hcont : ContinuousOn hi
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) | x j = 0} :=
      ((hDc.clm_apply continuousOn_const).neg).mono hT
    have hsup : (⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) | x j = 0},
        ENNReal.ofReal |hi x|) ≤ ENNReal.ofReal M := by
      refine gt836_chart_iSup_le (g := fun x => |hi x|) fun x hx => ?_
      calc |hi x| = ‖fderiv ℝ b x (PiLp.single 2 i (1 : ℝ))‖ := by
            show |-(fderiv ℝ b x (PiLp.single 2 i (1 : ℝ)))| = _
            rw [abs_neg, Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ b x‖ * ‖(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M := by rw [gt836_chart_single_norm, mul_one]; exact hbD x (hT hx)
    have hhol : eHolderNorm β (fun x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) |
        x j = 0} => hi x) ≤ ENNReal.ofReal M := by
      refine gt836_chart_eHolderNorm_le hM.le fun x hx x' hx' => ?_
      have hdiff : hi x - hi x' =
          -((fderiv ℝ b x - fderiv ℝ b x') (PiLp.single 2 i (1 : ℝ))) := by
        simp only [hhi, ContinuousLinearMap.sub_apply]
        ring
      calc dist (hi x) (hi x') = ‖(fderiv ℝ b x - fderiv ℝ b x') (PiLp.single 2 i (1 : ℝ))‖ := by
            rw [Real.dist_eq, hdiff, abs_neg, Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ b x - fderiv ℝ b x'‖ *
            ‖(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * dist x x' ^ (β : ℝ) := by
            rw [gt836_chart_single_norm, mul_one]
            exact hbH x (hT hx) x' (hT hx')
    have hN : (⨆ x : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) | x j = 0},
        ENNReal.ofReal |hi x|) + eHolderNorm β (fun x : {x ∈ Metric.ball
          (0 : EuclideanSpace ℝ (Fin n)) (2 * r) | x j = 0} => hi x) ≤
        ENNReal.ofReal (2 * M) := by
      rw [show (2 : ℝ) * M = M + M by ring, ENNReal.ofReal_add hM.le hM.le]
      exact add_le_add hsup hhol
    obtain ⟨wi, hw, h1, h2, h3⟩ := hlift hi hcont (lt_of_le_of_lt hN ENNReal.ofReal_lt_top)
    refine ⟨wi, hw, h1, h2, h3.trans ?_⟩
    calc ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * M) :=
          mul_le_mul_of_nonneg_left hN zero_le
      _ = ENNReal.ofReal Cw := (ENNReal.ofReal_mul hC.le).symm
  choose w hwd hwC hjet hwN using hex
  have hwD : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ (w i) x‖ ≤ Cw := by
    intro i x hx
    have h := hwN i
    simp only [PaperFormalization.Section2.section2C1BetaNorm,
      PaperFormalization.Section3.section3SupNorm,
      PaperFormalization.Section3.section3HolderSeminorm] at h
    exact gt836_chart_le_of_iSup_le (g := fun x => ‖fderiv ℝ (w i) x‖) hCw
      (le_trans (le_trans le_add_self le_self_add) h) x hx
  have hwH : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ (w i) x - fderiv ℝ (w i) x'‖ ≤ Cw * dist x x' ^ (β : ℝ) := by
    intro i x hx x' hx'
    have h := hwN i
    simp only [PaperFormalization.Section2.section2C1BetaNorm,
      PaperFormalization.Section3.section3SupNorm,
      PaperFormalization.Section3.section3HolderSeminorm] at h
    have h' := gt836_chart_dist_le_of_eHolderNorm_le hCw (le_trans le_add_self h) x hx x' hx'
    rwa [dist_eq_norm] at h'
  exact gt836_chart_core j hβ1.le hr hM hs hsr hCw le_rfl le_rfl hL₀s hsmall1 hsmall2 rfl rfl
    (le_trans (le_max_left KK 0) (le_add_of_nonneg_right zero_le_one)) hb0 hbC hbP hbD hbH hwd
    hwC hjet hwD hwH

end PaperFormalization.Internal

end
