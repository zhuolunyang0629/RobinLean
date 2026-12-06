module

public import PaperFormalization.Internal.GT836ConormalChartEstimates
public import PaperFormalization.Internal.GT836ConormalChartSideBound
public import PaperFormalization.Internal.GT836ConormalChartMatrixProps

/-! # V02 conormal chart: the chart from a normal lift family, with explicit constants -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_core {n : ℕ} (j : Fin n) {β : ℝ≥0} (hβ1 : β ≤ 1)
    {r M s L lam K L₀ H Cw : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hs : 0 < s) (hsr : s < r) (hCw : 0 ≤ Cw)
    (hL₀ : 1 + M + n * Cw ≤ L₀) (hH : M + n * Cw ≤ H)
    (hL₀s : L₀ * s ≤ r / 2) (hsmall1 : H * s ^ (β : ℝ) ≤ 1 / 2)
    (hsmall2 : (H + M * H + M * L₀ ^ 2) * (2 * s) ^ (β : ℝ) ≤ 1 / 2)
    (hL : L = r + L₀ + 8 * H + 2) (hlam : lam = 1 / (2 ^ n * L₀ ^ 2))
    (hK : L₀ ^ n * (n * 2 ^ 2) + (n * L₀ ^ (n - 1) * H * (n * 2 ^ 2) +
      L₀ ^ n * (n * (2 * 2 * (4 * H)))) ≤ K)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hb0 : b 0 = 0)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r)))
    (hbP : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      b (gt836_normalProjection n j x) = b x)
    (hbD : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r), ‖fderiv ℝ b x‖ ≤ M)
    (hbH : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      ‖fderiv ℝ b x - fderiv ℝ b x'‖ ≤ M * dist x x' ^ (β : ℝ))
    (hwd : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, DifferentiableAt ℝ (w i) x)
    (hwC : ∀ i, ContDiffOn ℝ 1 (w i) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hjet : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, x j = 0 →
      w i x = 0 ∧ ∀ k : Fin n, fderiv ℝ (w i) x (PiLp.single 2 k (1 : ℝ)) =
        if k = j then -fderiv ℝ b x (PiLp.single 2 i (1 : ℝ)) else 0)
    (hwD : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ (w i) x‖ ≤ Cw)
    (hwH : ∀ i, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ (w i) x - fderiv ℝ (w i) x'‖ ≤ Cw * dist x x' ^ (β : ℝ)) :
  let E := EuclideanSpace ℝ (Fin n)
  let e : E := PiLp.single 2 j (1 : ℝ)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  let norm1 := fun (S : Set E) (f : E → E) =>
    (⨆ x : S, ENNReal.ofReal ‖f x‖) +
    (⨆ x : S, ENNReal.ofReal ‖fderiv ℝ f x‖) +
    eHolderNorm β (fun x : S => fderiv ℝ f x)
  let norm0 := fun (S : Set E) (f : E → ℝ) =>
    (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm β (fun x : S => f x)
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
  dsimp only
  subst hL hlam
  have hP : ∀ x : EuclideanSpace ℝ (Fin n),
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n)) =
        gt836_normalProjection n j x := by
    intro x
    ext i
    simp [gt836_normalProjection_apply]
  have hnCw : 0 ≤ (n : ℝ) * Cw := mul_nonneg (Nat.cast_nonneg n) hCw
  have hL₀1 : 1 ≤ L₀ := by linarith
  have hL₀0 : 0 ≤ L₀ := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hr4 : r ≤ 4 * r := by linarith
  have hsr' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball hsr.le
  have hr4' : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 (4 * r) :=
    Metric.ball_subset_ball hr4
  have hbd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      DifferentiableAt ℝ b x := fun x hx =>
    (hbC.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hbj : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * r),
      fderiv ℝ b x (PiLp.single 2 j (1 : ℝ)) = 0 := fun x hx =>
    gt836_chart_fderiv_normal_eq_zero j Metric.isOpen_ball hbP hx (hbd x hx)
  set Ψ := gt836_chartMap j b w with hΨdef
  have hΨd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      HasFDerivAt Ψ (gt836_chartDeriv j b w y) y := fun y hy =>
    gt836_chartMap_hasFDerivAt j (hbd y (hr4' hy)) (fun i => hwd i y hy)
  have hfd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      fderiv ℝ Ψ y = gt836_chartDeriv j b w y := fun y hy => (hΨd y hy).fderiv
  have hΨC : ContDiffOn ℝ 1 Ψ (Metric.ball 0 s) :=
    (gt836_chartMap_contDiffOn j (hbC.mono hr4') hwC).mono hsr'
  have h0r : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r :=
    Metric.mem_ball_self hr
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨdef, gt836_chartMap_of_zero j (fun i => (hjet i 0 h0r (by simp)).1), hb0, zero_smul,
      add_zero]
  have hD : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ Ψ y‖ ≤ L₀ := by
    intro y hy
    rw [hfd y (hsr' hy)]
    refine (gt836_chartDeriv_norm_le j b w y).trans ?_
    have h1 := hbD y (hr4' (hsr' hy))
    have h2 : ∑ i, ‖fderiv ℝ (w i) y‖ ≤ ∑ _i : Fin n, Cw :=
      Finset.sum_le_sum fun i _ => hwD i y (hsr' hy)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  have hHo : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ Ψ y - fderiv ℝ Ψ y'‖ ≤ H * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy'
    rw [hfd y (hsr' hy), hfd y' (hsr' hy')]
    refine (gt836_chartDeriv_sub_norm_le j b w y y').trans ?_
    have h1 := hbH y (hr4' (hsr' hy)) y' (hr4' (hsr' hy'))
    have h2 : ∑ i, ‖fderiv ℝ (w i) y - fderiv ℝ (w i) y'‖ ≤
        ∑ _i : Fin n, Cw * dist y y' ^ (β : ℝ) :=
      Finset.sum_le_sum fun i _ => hwH i y (hsr' hy) y' (hsr' hy')
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hd : 0 ≤ dist y y' ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hH hd
    nlinarith
  have hbnd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 → ∀ v,
      fderiv ℝ Ψ y v = v + fderiv ℝ b y v • PiLp.single 2 j (1 : ℝ) - v j • gradient b y := by
    intro y hy hyj v
    rw [hfd y (hsr' hy)]
    exact gt836_chartDeriv_apply_of_jet j (fun i k => (hjet i y (hsr' hy) hyj).2 k) v
  have hA₀ : ∀ v, ‖v‖ ≤ ‖fderiv ℝ Ψ 0 v‖ := fun v =>
    gt836_chart_skew_lower j (fderiv ℝ b 0) (gradient b 0) (gt836_chart_inner_gradient b 0)
      (fderiv ℝ Ψ 0) (hbnd 0 (Metric.mem_ball_self hs) (by simp)) v
  obtain ⟨χ, hopen, hbij, hleft, hright, hχC, hΨs, hLipΨ, hLipχ, hχs, hχD, hχH, hinv, hBH,
    hdet⟩ := gt836_chart_estimates hβ1 hs hL₀0 hH0 hΨC hΨ0 hD hHo hA₀ hsmall1
  have hgj : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 →
      (gradient b y) j = 0 := fun y hy _ => by
    rw [gt836_chart_gradient_apply]
    exact hbj y (hr4' (hsr' hy))
  have hΨb : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, z j = 0 →
      Ψ z = z + b z • PiLp.single 2 j (1 : ℝ) ∧
      fderiv ℝ Ψ z (PiLp.single 2 j (1 : ℝ)) = PiLp.single 2 j (1 : ℝ) - gradient b z := by
    intro z hz hzj
    refine ⟨gt836_chartMap_of_zero j (fun i => (hjet i z (hsr' hz) hzj).1), ?_⟩
    rw [hbnd z hz hzj, hbj z (hr4' (hsr' hz))]
    simp
  have hΨL : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖Ψ z - Ψ z'‖ ≤ L₀ * ‖z - z'‖ := by
    intro z hz z' hz'
    have h := hLipΨ.dist_le_mul z hz z' hz'
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL₀0] at h
  refine ⟨⟨Ψ '' Metric.ball 0 s, hopen⟩, Ψ, χ, hbij, hleft, hright, hΨC, hχC, ?_, ?_, ?_, ?_,
    ?_, hΨb, ?_⟩
  · exact hLipΨ.weaken (Real.toNNReal_le_toNNReal (by linarith))
  · refine hLipχ.weaken ?_
    rw [show (2 : ℝ≥0) = Real.toNNReal 2 by simp]
    exact Real.toNNReal_le_toNNReal (by linarith)
  · refine (gt836_chart_norm1_le (mul_nonneg hL₀0 hs.le) hL₀0 hH0 hΨs hD hHo).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith
  · refine (gt836_chart_norm1_le hs.le zero_le_two (by linarith) hχs hχD hχH).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith
  · intro y hy
    simp only [hP]
    exact gt836_chart_side_lower j hβ1 hs hM.le hL₀1 hH0 (by linarith) (by linarith) hbd hbD
      hbH hbj (fun z hz => (hΨd z (hsr' hz)).differentiableAt) hD hHo hΨL hΨs hΨb hsmall2 y hy
  · exact gt836_chart_matrix_props j (by linarith) hH0 rfl hK hD hHo
      (fun y hy => hχD (Ψ y) ⟨y, hy, rfl⟩) hinv hBH hdet hbnd hgj

end PaperFormalization.Internal

end
