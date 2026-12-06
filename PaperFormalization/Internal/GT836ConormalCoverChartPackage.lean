module

public import PaperFormalization.Internal.GT836ConormalChart
public import PaperFormalization.Internal.GT836ConormalCoverAux
public import PaperFormalization.Internal.GT836FlatEstimateFold

/-! # Local conormal estimate: the conormal chart shrunk for the flat equation and flat estimate (input-free)

`gt836_v10_chart_package`: the conormal chart (`gt836_conormal_chart`) at `(n, j, β, R, M)` with the radius shrunk to `min s₀ (R / L)` so that the
chart image lies in `B(0, 4R)` (a hypothesis of the flat equation), together with `Ψ 0 = 0`, `χ 0 = 0`,
the derivative bounds, the Lipschitz and Hölder data of `χ` used by `gt836_v10_transfer`, and the chart's
coefficient bounds restricted to the shrunk ball (the flat conormal estimate's coefficient hypotheses except `A_jj = 1`,
which comes from the boundary jet). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- The conormal chart shrunk to `s ≤ R / L` (so the chart image `D ⊆ B(0, 4R)`, as the flat equation requires), with the data
consumed by the flat equation, the flat conormal estimate and `gt836_v10_transfer`. -/
theorem gt836_v10_chart_package (n : ℕ) (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    ∃ s L lam K : ℝ, 0 < s ∧ s < R ∧ 0 < L ∧ 0 < lam ∧ 0 < K ∧
    let E := EuclideanSpace ℝ (Fin n)
    let e : E := PiLp.single 2 j (1 : ℝ)
    let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
    ∀ b : E → ℝ,
    b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball (0 : E) (4 * R)) →
    (∀ x ∈ Metric.ball (0 : E) (4 * R), b (P x) = b x) →
    ((⨆ x : Metric.ball (0 : E) (4 * R), ENNReal.ofReal |b x|) +
      (⨆ x : Metric.ball (0 : E) (4 * R), ENNReal.ofReal ‖fderiv ℝ b x‖) +
      eHolderNorm β (fun x : Metric.ball (0 : E) (4 * R) => fderiv ℝ b x) ≤
        ENNReal.ofReal M) →
    ∃ (D : TopologicalSpace.Opens E) (Ψ χ : E → E),
      (D : Set E) ⊆ Metric.ball (0 : E) (4 * R) ∧
      Set.BijOn Ψ (Metric.ball (0 : E) s) (D : Set E) ∧
      (∀ y ∈ Metric.ball (0 : E) s, χ (Ψ y) = y) ∧
      (∀ x ∈ (D : Set E), Ψ (χ x) = x) ∧
      ContDiffOn ℝ 1 Ψ (Metric.ball (0 : E) s) ∧
      ContDiffOn ℝ 1 χ (D : Set E) ∧
      (∀ y ∈ Metric.ball (0 : E) s, ‖fderiv ℝ Ψ y‖ ≤ L) ∧
      (∀ x ∈ (D : Set E), ‖fderiv ℝ χ x‖ ≤ L) ∧
      LipschitzOnWith (Real.toNNReal L) χ (D : Set E) ∧
      eHolderNorm β (fun x : (D : Set E) => fderiv ℝ χ x) ≤ ENNReal.ofReal L ∧
      Ψ 0 = 0 ∧ χ 0 = 0 ∧
      (∀ y ∈ Metric.ball (0 : E) s, (0 < y j ↔ b (P (Ψ y)) < Ψ y j) ∧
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
      (∀ i k : Fin n, (⨆ x : Metric.ball (0 : E) s, ENNReal.ofReal |A i k x|) +
          eHolderNorm β (fun x : Metric.ball (0 : E) s => A i k x) ≤ ENNReal.ofReal K) ∧
      (∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
        ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) := by
  obtain ⟨s₀, L, lam, K, hs₀, hs₀R, hL, hlam, hK, hchart⟩ :=
    gt836_conormal_chart n j β hβ0 hβ1 R M hR hM
  have hs : 0 < min s₀ (R / L) := lt_min hs₀ (div_pos hR hL)
  have hss : min s₀ (R / L) ≤ s₀ := min_le_left _ _
  have hLs : L * min s₀ (R / L) ≤ 4 * R := by
    have h1 : L * min s₀ (R / L) ≤ L * (R / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
    rw [mul_div_cancel₀ R hL.ne'] at h1
    linarith
  refine ⟨min s₀ (R / L), L, lam, K, hs, lt_of_le_of_lt hss hs₀R, hL, hlam, hK, ?_⟩
  dsimp only at hchart ⊢
  intro b hb0 hbC hbP hbN
  obtain ⟨D, Ψ, χ, hbij, hχΨ, hΨχ, hΨC, hχC, hΨL, hχL, hn1Ψ, hn1χ, hside, hjet, hell, hAK, hmix⟩ :=
    hchart b hb0 hbC hbP hbN
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (min s₀ (R / L)) ⊆ Metric.ball 0 s₀ :=
    Metric.ball_subset_ball hss
  -- `Ψ 0 = 0` from the jet, `χ 0 = 0`
  have hΨ0 : Ψ 0 = 0 := by
    have := (hjet 0 (Metric.mem_ball_self hs₀) (by simp)).1
    rw [this, hb0, zero_smul, add_zero]
  have hχ0 : χ 0 = 0 := by
    have := hχΨ 0 (Metric.mem_ball_self hs₀)
    rwa [hΨ0] at this
  obtain ⟨hD'o, hD'D, hbij', hD'R⟩ := gt836_v10_chart_shrink hs hss hL hLs D.isOpen hbij hχΨ hΨχ
    (hχC.continuousOn) hΨL hΨ0
  have hDχ : ∀ x ∈ (D : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ χ x‖ ≤ L := by
    intro x hx
    have h1 : ENNReal.ofReal ‖fderiv ℝ χ x‖ ≤ ENNReal.ofReal L :=
      le_trans (le_iSup (fun y : (D : Set (EuclideanSpace ℝ (Fin n))) =>
        ENNReal.ofReal ‖fderiv ℝ χ y‖) ⟨x, hx⟩) (le_trans (le_trans le_add_self le_self_add) hn1χ)
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).1 h1
  have hDΨ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s₀, ‖fderiv ℝ Ψ y‖ ≤ L := by
    intro y hy
    have h1 : ENNReal.ofReal ‖fderiv ℝ Ψ y‖ ≤ ENNReal.ofReal L :=
      le_trans (le_iSup (fun z : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s₀ =>
        ENNReal.ofReal ‖fderiv ℝ Ψ z‖) ⟨y, hy⟩) (le_trans (le_trans le_add_self le_self_add) hn1Ψ)
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).1 h1
  have hHχ : eHolderNorm β (fun x : (D : Set (EuclideanSpace ℝ (Fin n))) => fderiv ℝ χ x) ≤
      ENNReal.ofReal L := le_trans le_add_self hn1χ
  refine ⟨⟨(D : Set (EuclideanSpace ℝ (Fin n))) ∩ χ ⁻¹' Metric.ball 0 (min s₀ (R / L)), hD'o⟩,
    Ψ, χ, hD'R, hbij', fun y hy => hχΨ y (hsub hy), fun x hx => hΨχ x (hD'D hx), hΨC.mono hsub,
    hχC.mono hD'D, fun y hy => hDΨ y (hsub hy), fun x hx => hDχ x (hD'D hx), hχL.mono hD'D, ?_,
    hΨ0, hχ0, fun y hy => (hside y (hsub hy)).2, fun y hy => hjet y (hsub hy), ?_, ?_, ?_⟩
  · exact le_trans (gt836_v10b_eHolderNorm_comp_le β
      (fun x : (D : Set (EuclideanSpace ℝ (Fin n))) => fderiv ℝ χ x)
      (fun x : ↥((D : Set (EuclideanSpace ℝ (Fin n))) ∩ χ ⁻¹' Metric.ball 0 (min s₀ (R / L))) =>
        (⟨x.1, hD'D x.2⟩ : (D : Set (EuclideanSpace ℝ (Fin n))))) (fun _ _ => le_rfl)) hHχ
  · intro y hy
    exact hell y (hsub hy)
  · intro i k
    exact (gt836_v10b_c0_mono β hsub (fun y => |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
      ∑ l : Fin n, ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k)).trans (hAK i k)
  · intro y hy
    exact hmix y (hsub hy)

end PaperFormalization.Internal

end
