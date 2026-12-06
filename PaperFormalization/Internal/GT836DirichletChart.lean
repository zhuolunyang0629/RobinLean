module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # Anisotropic chart: definitions, inverse identities and mapping properties

`chart a Q K b s M z = a + Q⁻¹(s Y, b(s Y) + s (M + 1) τ)` with `(Y, τ) = K⁻¹ z` (with
`s = r/(4(M+1))`), and its inverse `chartInv`. The upper half ball `B(0,2) ∩ {z_j > 0}` goes into `W`,
the flat portion into `∂W ∩ B(a, r)`, and `W ∩ B(a, s/2)` (= the target set) into `B(0,1) ∩ {z_j > 0}`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- Euclidean `n`-space (local abbreviation; `PaperFormalization.Internal.E` is taken). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The anisotropic graph chart `Ψ(z) = a + Q⁻¹(s Y, b(s Y) + s (M + 1) τ)`, `(Y, τ) = K⁻¹ z`. -/
noncomputable def chart {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z : E n) : E n :=
  a + Q.symm (WithLp.toLp 2 (s • (K.symm z).fst,
    b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd))

/-- The inverse chart `χ(x) = K(Y'/s, (t' − b Y')/(s (M + 1)))`, `(Y', t') = Q(x − a)`. -/
noncomputable def chartInv {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (x : E n) : E n :=
  K (WithLp.toLp 2 (s⁻¹ • (Q (x - a)).fst,
    ((Q (x - a)).snd - b (Q (x - a)).fst) / (s * (M + 1))))

theorem chartInv_chart {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M : ℝ} (hs : s ≠ 0)
    (hM : M + 1 ≠ 0) (z : E n) : chartInv a Q K b s M (chart a Q K b s M z) = z := by
  simp only [chart, chartInv, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, inv_smul_smul₀ hs, add_sub_cancel_left]
  have h : s * (M + 1) * (K.symm z).snd / (s * (M + 1)) = (K.symm z).snd := by
    field_simp
  rw [h]
  exact K.apply_symm_apply z

theorem chart_chartInv {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M : ℝ} (hs : s ≠ 0)
    (hM : M + 1 ≠ 0) (x : E n) : chart a Q K b s M (chartInv a Q K b s M x) = x := by
  simp only [chart, chartInv, LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, smul_inv_smul₀ hs]
  have h : b (Q (x - a)).fst + s * (M + 1) *
      (((Q (x - a)).snd - b (Q (x - a)).fst) / (s * (M + 1))) = (Q (x - a)).snd := by
    field_simp
    ring
  rw [h]
  have h1 : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
  rw [h1, LinearIsometryEquiv.symm_apply_apply]
  abel

/-- Norm in the product frame. -/
theorem norm_frame_sq {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (y : E (n - 1)) (t : ℝ) :
    ‖Q.symm (WithLp.toLp 2 (y, t))‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Graph bound: `|b y| ≤ M ‖y‖` on `B(0, r)` from `b 0 = 0` and `‖Db‖ ≤ M`. -/
theorem graph_abs_le {m : ℕ} {b : E m → ℝ} {r M : ℝ} (hb0 : b 0 = 0)
    (hbd : ∀ y ∈ Metric.ball (0 : E m) r, DifferentiableAt ℝ b y)
    (hDb : ∀ y ∈ Metric.ball (0 : E m) r, ‖fderiv ℝ b y‖ ≤ M)
    {y : E m} (hy : y ∈ Metric.ball (0 : E m) r) : |b y| ≤ M * ‖y‖ := by
  have hr : (0 : E m) ∈ Metric.ball (0 : E m) r := Metric.mem_ball_self
    (lt_of_le_of_lt (norm_nonneg y) (mem_ball_zero_iff.1 hy))
  have := (convex_ball (0 : E m) r).norm_image_sub_le_of_norm_fderiv_le hbd hDb hr hy
  rwa [hb0, sub_zero, sub_zero, Real.norm_eq_abs] at this


/-- Vertical distance in the frame `x = a + Q⁻¹(y, t)`. -/
theorem frame_vert {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (y : E (n - 1)) (t t' : ℝ) :
    dist (a + Q.symm (WithLp.toLp 2 (y, t))) (a + Q.symm (WithLp.toLp 2 (y, t'))) = |t - t'| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    ← WithLp.toLp_sub 2 ((y, t) : E (n - 1) × ℝ) (y, t'), Prod.mk_sub_mk,
    sub_self, WithLp.norm_toLp_snd, Real.norm_eq_abs]

section Geometry

variable {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
  (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ}

/-- The model point `z` has frame coordinates `(K⁻¹ z).fst, (K⁻¹ z).snd` with the normal one equal
to `z j`. -/
theorem frame_snd_eq {j : Fin n} (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (z : E n) : (K.symm z).snd = z j := by
  have h1 : WithLp.toLp 2 ((K.symm z).fst, (K.symm z).snd) = K.symm z := rfl
  conv_rhs => rw [← K.apply_symm_apply z, ← h1]
  rw [hK]

/-- The chart maps the open ball `B(0, 2)` into the graph cylinder and into `B(a, r)`. -/
theorem chart_bounds (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖) {z : E n} (hz : ‖z‖ < 2) :
    ‖s • (K.symm z).fst‖ < r ∧
      |b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd| < r ∧
      dist (chart a Q K b s M z) a < r := by
  have hKz : ‖K.symm z‖ < 2 := by rwa [LinearIsometryEquiv.norm_map]
  have hY : ‖(K.symm z).fst‖ < 2 := lt_of_le_of_lt (WithLp.norm_fst_le (x := K.symm z)) hKz
  have hτ : |(K.symm z).snd| < 2 := by
    have := WithLp.norm_snd_le (x := K.symm z)
    rw [Real.norm_eq_abs] at this
    linarith
  have hsY : ‖s • (K.symm z).fst‖ = s * ‖(K.symm z).fst‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hsYr : ‖s • (K.symm z).fst‖ < r := by
    rw [hsY, ← hsr]; nlinarith [norm_nonneg (K.symm z).fst]
  have hbY := hbabs _ (mem_ball_zero_iff.2 hsYr)
  rw [hsY] at hbY
  have ht : |b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd| < s * (4 * M + 2) := by
    have h1 := abs_add_le (b (s • (K.symm z).fst)) (s * (M + 1) * (K.symm z).snd)
    have h2 : |s * (M + 1) * (K.symm z).snd| = s * (M + 1) * |(K.symm z).snd| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    have h3 : M * (s * ‖(K.symm z).fst‖) ≤ M * (s * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY.le hs.le) hM.le
    have h4 : s * (M + 1) * |(K.symm z).snd| < s * (M + 1) * 2 :=
      mul_lt_mul_of_pos_left hτ (by positivity)
    linarith
  refine ⟨hsYr, by rw [← hsr]; nlinarith, ?_⟩
  rw [dist_eq_norm, chart, add_sub_cancel_left]
  have hsq := norm_frame_sq Q (s • (K.symm z).fst)
    (b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd)
  have hr0 : 0 < r := by rw [← hsr]; positivity
  refine lt_of_pow_lt_pow_left₀ 2 hr0.le ?_
  rw [hsq]
  have e1 : ‖s • (K.symm z).fst‖ ^ 2 < (2 * s) ^ 2 := by
    rw [hsY]; exact pow_lt_pow_left₀ (by nlinarith [norm_nonneg (K.symm z).fst])
      (by positivity) two_ne_zero
  have e2 : (b (s • (K.symm z).fst) + s * (M + 1) * (K.symm z).snd) ^ 2 < (s * (4 * M + 2)) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ ht (abs_nonneg _) two_ne_zero
  rw [← hsr]
  nlinarith

/-- Upper half ball into `W`. -/
theorem chart_mem_W {W : Set (E n)} {j : Fin n}
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ W ↔ b y < t))
    {z : E n} (hz : ‖z‖ < 2) (hzj : 0 < z j) : chart a Q K b s M z ∈ W := by
  obtain ⟨h1, h2, -⟩ := chart_bounds a Q K b hs hM hsr hbabs hz
  refine (hgraph _ _ h1 h2).2 ?_
  rw [frame_snd_eq K hK z]
  have : 0 < s * (M + 1) * z j := by positivity
  linarith

/-- Flat portion into `∂W`. -/
theorem chart_mem_frontier {W : TopologicalSpace.Opens (E n)} {j : Fin n}
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t))
    {z : E n} (hz : ‖z‖ < 2) (hzj : z j = 0) :
    chart a Q K b s M z ∈ frontier (W : Set (E n)) := by
  obtain ⟨h1, h2, -⟩ := chart_bounds a Q K b hs hM hsr hbabs hz
  have hτ : (K.symm z).snd = 0 := by rw [frame_snd_eq K hK z, hzj]
  set y := s • (K.symm z).fst with hy
  have hc : chart a Q K b s M z = a + Q.symm (WithLp.toLp 2 (y, b y)) := by
    rw [chart, hτ, mul_zero, add_zero]
  rw [hτ, mul_zero, add_zero] at h2
  rw [hc]
  show _ ∈ closure (W : Set (E n)) ∧ _ ∉ interior (W : Set (E n))
  refine ⟨?_, by rw [W.isOpen.interior_eq]; exact fun h => lt_irrefl _ ((hgraph y _ h1 h2).1 h)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hgap : 0 < r - |b y| := by linarith
  set δ := min (ε / 2) ((r - |b y|) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 := min_le_left (ε / 2) ((r - |b y|) / 2)
  have hδ2 := min_le_right (ε / 2) ((r - |b y|) / 2)
  refine ⟨a + Q.symm (WithLp.toLp 2 (y, b y + δ)), (hgraph y _ h1 ?_).2 (by linarith), ?_⟩
  · calc |b y + δ| ≤ |b y| + |δ| := abs_add_le _ _
      _ = |b y| + δ := by rw [abs_of_pos hδ0]
      _ < r := by linarith
  · rw [frame_vert]
    rw [show b y - (b y + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]
    linarith

/-- The target set `S = W ∩ B(a, s/2)` is mapped by the inverse chart into the open upper half of
`B(0, 1)`. -/
theorem chartInv_mem {W : Set (E n)} {j : Fin n}
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ W ↔ b y < t))
    {x : E n} (hxW : x ∈ W) (hxa : dist x a < s / 2) :
    ‖chartInv a Q K b s M x‖ < 1 ∧ 0 < chartInv a Q K b s M x j := by
  set y := (Q (x - a)).fst with hy
  set t := (Q (x - a)).snd with ht
  have hQ : ‖Q (x - a)‖ = dist x a := by rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
  have hyd : ‖y‖ ≤ dist x a := hQ ▸ WithLp.norm_fst_le (x := Q (x - a))
  have htd : |t| ≤ dist x a := by
    have := WithLp.norm_snd_le (x := Q (x - a)); rw [Real.norm_eq_abs, hQ] at this; exact this
  have hr0 : s / 2 < r := by rw [← hsr]; nlinarith
  have hyr : ‖y‖ < r := by linarith
  have htr : |t| < r := by linarith
  have hx : a + Q.symm (WithLp.toLp 2 (y, t)) = x := by
    have h1 : WithLp.toLp 2 (y, t) = Q (x - a) := rfl
    rw [h1, LinearIsometryEquiv.symm_apply_apply]; abel
  have hbt : b y < t := (hgraph y t hyr htr).1 (hx ▸ hxW)
  have hby := hbabs y (mem_ball_zero_iff.2 hyr)
  have hsM : 0 < s * (M + 1) := by positivity
  have hτ0 : 0 < (t - b y) / (s * (M + 1)) := div_pos (by linarith) hsM
  have hτ1 : (t - b y) / (s * (M + 1)) < 1 / 2 := by
    rw [div_lt_iff₀ hsM]
    have : M * ‖y‖ ≤ M * dist x a := mul_le_mul_of_nonneg_left hyd hM.le
    have h2 := (abs_le.1 htd).2
    have h3 := (abs_le.1 hby).1
    nlinarith
  have hY : ‖s⁻¹ • y‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
    linarith
  refine ⟨?_, ?_⟩
  · have hsq : ‖chartInv a Q K b s M x‖ ^ 2 = ‖s⁻¹ • y‖ ^ 2 + ((t - b y) / (s * (M + 1))) ^ 2 := by
      rw [chartInv, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
        WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      rfl
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [hsq, one_pow]
    nlinarith [norm_nonneg (s⁻¹ • y)]
  · rw [chartInv, hK]
    exact hτ0

end Geometry

end PaperFormalization.Internal.GT836V11

end
