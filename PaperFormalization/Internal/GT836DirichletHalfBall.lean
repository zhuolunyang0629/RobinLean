module

public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2BallLipschitz
public import PaperFormalization.Internal.GapDomainFrame
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The upper half ball `B(0,2) ∩ {x_j > 0}` has Lipschitz boundary

Needed for `boundary_trace` on the model half ball (trace through a chart with `W' = W*`, and the half-ball zero trace). Flat points: the frame `K`
with `φ = 0`; sphere points: the ball chart (`section2_ball_has_lipschitz_boundary`), shrunk to stay in
`{x_j > 0}`; corner points: vertical axis `(e_j − p/2)/√2` and `φ = max(−√2 w_j, √2 − √(2 − 2⟪p,w⟫ − ‖w‖²))`. -/

set_option autoImplicit false

public section

open scoped NNReal RealInnerProductSpace

namespace PaperFormalization.Internal.GT836V11

theorem norm_toLp_le {m : ℕ} (y : E m) (t : ℝ) :
    ‖(WithLp.toLp 2 (y, t) : WithLp 2 (E m × ℝ))‖ ≤ ‖y‖ + |t| := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg y, abs_nonneg t]

theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |√a - √b| ≤ |a - b| / 2 := by
  have hsa : 1 ≤ √a := Real.one_le_sqrt.2 ha
  have hsb : 1 ≤ √b := Real.one_le_sqrt.2 hb
  have hprod : (√a - √b) * (√a + √b) = a - b := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← hprod, abs_mul, abs_of_pos (by linarith : 0 < √a + √b)]
  nlinarith [abs_nonneg (√a - √b)]


/-- Lipschitz chart of the half ball `{x ∈ B(0,2) | 0 < x j}` at a corner point `p`
(`‖p‖ = 2`, `p j = 0`): vertical axis `e = (e_j − p/2)/√2`, graph
`φ = max(−√2 w_j, √2 − √(2 − 2⟪p, w⟫ − ‖w‖²))`. -/
theorem corner_chart {n : ℕ} (j : Fin n) (Q0 : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (p : E n) (hp2 : ‖p‖ = 2) (hpj : p j = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ), ∃ φ : E (n - 1) → ℝ, φ 0 = 0 ∧
      ∃ Kφ : ℝ≥0, LipschitzOnWith Kφ φ (Metric.ball 0 r) ∧
      ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
        (p + Q.symm (WithLp.toLp 2 (y, t)) ∈ {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} ↔
          φ y < t) := by
  set s2 : ℝ := √2 with hs2
  have hs2pos : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lt : s2 < 3 / 2 := by nlinarith
  have hs2gt : 1 < s2 := by nlinarith
  obtain ⟨ej, hej⟩ : ∃ v : E n, v = PiLp.single 2 j (1 : ℝ) := ⟨_, rfl⟩
  have hinej : ∀ x : E n, ⟪ej, x⟫ = x j := fun x => by
    rw [hej]
    have := EuclideanSpace.inner_single_left j (1 : ℝ) x
    simpa using this
  have hejnorm : ‖ej‖ = 1 := by rw [hej, PiLp.norm_single, norm_one]
  have hcoord : ∀ x : E n, |x j| ≤ ‖x‖ := fun x => by
    rw [← hinej]; exact (abs_real_inner_le_norm ej x).trans (by rw [hejnorm, one_mul])
  obtain ⟨e, he⟩ : ∃ v : E n, v = s2⁻¹ • (ej - (1 / 2 : ℝ) • p) := ⟨_, rfl⟩
  have hpp : ⟪p, p⟫ = 4 := by rw [real_inner_self_eq_norm_sq, hp2]; norm_num
  have hejj : ⟪ej, ej⟫ = 1 := by rw [hinej, hej]; simp
  have hpe : ⟪p, e⟫ = -s2 := by
    rw [he, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm, hinej, hpj, hpp]
    field_simp
    nlinarith
  have hee : ⟪e, e⟫ = 1 := by
    rw [he, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hejj, hinej, hpj,
      real_inner_comm, hinej, hpj, hpp]
    simp only [conj_trivial]
    field_simp
    nlinarith
  have hen : ‖e‖ = 1 := by
    have h := real_inner_self_eq_norm_sq e
    rw [hee] at h
    nlinarith [norm_nonneg e]
  have hej_e : e j = s2⁻¹ := by
    rw [he]; simp [hej, hpj]
  -- the frame
  have hv : ‖Q0 e‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hen]
  obtain ⟨J, hJ⟩ := gap_axis_frame (Q0 e) hv
  let Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ) := Q0.trans J.symm
  have hQs : ∀ x, Q.symm x = Q0.symm (J x) := fun x => rfl
  let w : E (n - 1) → E n := fun y => Q.symm (WithLp.toLp 2 (y, 0))
  have hsplit : ∀ (y : E (n - 1)) (t : ℝ), Q.symm (WithLp.toLp 2 (y, t)) = w y + t • e := by
    intro y t
    have h1 : (WithLp.toLp 2 (y, t) : WithLp 2 (E (n - 1) × ℝ)) =
        WithLp.toLp 2 (y, 0) + WithLp.toLp 2 (0, t) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp
    rw [h1, map_add, hQs (WithLp.toLp 2 (0, t)), hJ, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have he' : e = Q.symm (WithLp.toLp 2 (0, 1)) := by
    rw [hQs, hJ, one_smul, LinearIsometryEquiv.symm_apply_apply]
  have hwe : ∀ y, ⟪w y, e⟫ = 0 := by
    intro y
    rw [he', LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
    simp
  have hwn : ∀ y, ‖w y‖ = ‖y‖ := by
    intro y
    simp only [w, LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]
  have hwsub : ∀ y y', w y - w y' = w (y - y') := by
    intro y y'
    simp only [w]
    rw [← map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  have hw0 : w 0 = 0 := by
    simp only [w]
    rw [show (WithLp.toLp 2 ((0 : E (n - 1)), (0 : ℝ)) : WithLp 2 (E (n - 1) × ℝ)) = 0 from rfl,
      map_zero]
  have hpw : ∀ y, |⟪p, w y⟫| ≤ 2 * ‖y‖ := fun y => by
    have := abs_real_inner_le_norm p (w y); rwa [hp2, hwn] at this
  -- the graph
  let D : E (n - 1) → ℝ := fun y => 2 - 2 * ⟪p, w y⟫ - ‖y‖ ^ 2
  let φ : E (n - 1) → ℝ := fun y => max (-s2 * (w y) j) (s2 - √(D y))
  have hD1 : ∀ y : E (n - 1), ‖y‖ < 1 / 10 → 1 ≤ D y := by
    intro y hy
    have h1 := (abs_le.1 (hpw y)).2
    have h2 := norm_nonneg y
    simp only [D]
    nlinarith
  refine ⟨1 / 10, by norm_num, Q, φ, ?_, 3, ?_, ?_⟩
  · simp only [φ, D, hw0, inner_zero_right, norm_zero]
    simp [hs2]
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy y' hy'
    rw [mem_ball_zero_iff] at hy hy'
    have hyy : ‖y - y'‖ = dist y y' := (dist_eq_norm y y').symm
    have hA : |(-s2 * (w y) j) - (-s2 * (w y') j)| ≤ s2 * dist y y' := by
      have e1 : (-s2 * (w y) j) - (-s2 * (w y') j) = -s2 * (w (y - y')) j := by
        rw [← hwsub]; simp only [PiLp.sub_apply]; ring
      rw [e1, abs_mul, abs_neg, abs_of_pos hs2pos, ← hyy, ← hwn (y - y')]
      exact mul_le_mul_of_nonneg_left (hcoord _) hs2pos.le
    have hDd : |D y - D y'| ≤ 5 * dist y y' := by
      have e1 : D y - D y' = 2 * ⟪p, w (y' - y)⟫ + (‖y'‖ - ‖y‖) * (‖y'‖ + ‖y‖) := by
        simp only [D]; rw [← hwsub, inner_sub_right]; ring
      rw [e1]
      have h1 := hpw (y' - y)
      have h2 : |‖y'‖ - ‖y‖| ≤ ‖y' - y‖ := abs_norm_sub_norm_le y' y
      have h3 : ‖y' - y‖ = dist y y' := by rw [dist_comm, dist_eq_norm]
      rw [h3] at h1 h2
      have h4 : |(‖y'‖ - ‖y‖) * (‖y'‖ + ‖y‖)| ≤ dist y y' * (1 / 5) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y'‖ + ‖y‖)]
        exact mul_le_mul h2 (by linarith) (by positivity) dist_nonneg
      have h5 : |2 * ⟪p, w (y' - y)⟫| ≤ 4 * dist y y' := by
        rw [abs_mul, abs_two]; linarith
      calc _ ≤ |2 * ⟪p, w (y' - y)⟫| + |(‖y'‖ - ‖y‖) * (‖y'‖ + ‖y‖)| := abs_add_le _ _
        _ ≤ 4 * dist y y' + dist y y' * (1 / 5) := add_le_add h5 h4
        _ ≤ 5 * dist y y' := by nlinarith [dist_nonneg (x := y) (y := y')]
    have hB : |(s2 - √(D y)) - (s2 - √(D y'))| ≤ 5 / 2 * dist y y' := by
      rw [show (s2 - √(D y)) - (s2 - √(D y')) = -(√(D y) - √(D y')) by ring, abs_neg]
      calc _ ≤ |D y - D y'| / 2 := abs_sqrt_sub_sqrt_le (hD1 y hy) (hD1 y' hy')
        _ ≤ 5 * dist y y' / 2 := by linarith
        _ = 5 / 2 * dist y y' := by ring
    rw [Real.dist_eq]
    simp only [NNReal.coe_ofNat]
    calc |φ y - φ y'| ≤ max |(-s2 * (w y) j) - (-s2 * (w y') j)|
          |(s2 - √(D y)) - (s2 - √(D y'))| := abs_max_sub_max_le_max _ _ _ _
      _ ≤ 3 * dist y y' := max_le (by nlinarith [dist_nonneg (x := y) (y := y')])
          (by nlinarith [dist_nonneg (x := y) (y := y')])
  · intro y t hy ht
    rw [hsplit]
    have hz : p + (w y + t • e) = p + w y + t • e := by abel
    rw [hz]
    have hzj : (p + w y + t • e) j = (w y) j + t * s2⁻¹ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpj, hej_e, zero_add]
    have hzn : ‖p + w y + t • e‖ ^ 2 = 4 + (s2 - t) ^ 2 - D y := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_smul_right,
        hpe, hwe, norm_smul, hen, hwn, hp2, Real.norm_eq_abs]
      simp only [D]
      rw [mul_one, sq_abs]
      linear_combination (-1 : ℝ) * hs2sq
    have hDy := hD1 y hy
    have hpos : 0 ≤ s2 - t := by
      have := (abs_lt.1 ht).2; linarith
    constructor
    · rintro ⟨hb, hj⟩
      rw [mem_ball_zero_iff] at hb
      refine max_lt ?_ ?_
      · rw [hzj] at hj
        have : 0 < s2 * ((w y) j + t * s2⁻¹) := mul_pos hs2pos hj
        rw [mul_add, mul_comm t, ← mul_assoc, mul_inv_cancel₀ hs2pos.ne', one_mul] at this
        linarith
      · have h4 : ‖p + w y + t • e‖ ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero
        rw [hzn] at h4
        have h5 : s2 - t < √(D y) := (Real.lt_sqrt hpos).2 (by linarith)
        linarith
    · intro h
      obtain ⟨h1, h2⟩ := max_lt_iff.1 h
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have h5 : s2 - t < √(D y) := by linarith
        have h6 := (Real.lt_sqrt hpos).1 h5
        have h7 : ‖p + w y + t • e‖ ^ 2 < 2 ^ 2 := by rw [hzn]; linarith
        exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 h7
      · rw [hzj]
        have : 0 < s2 * (w y) j + t := by linarith
        have h8 : (w y) j + t * s2⁻¹ = s2⁻¹ * (s2 * (w y) j + t) := by
          field_simp
        rw [h8]
        exact mul_pos (inv_pos.2 hs2pos) this


/-- The upper half ball `{x ∈ B(0,2) | 0 < x j}` has Lipschitz boundary (flat points: the frame `K`
with `φ = 0`; sphere points: the ball's chart, shrunk to stay in `{x_j > 0}`; corner points:
`corner_chart`). -/
theorem halfBall_has_lipschitz_boundary {n : ℕ} (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j}) :
    PaperFormalization.Geometry.has_lipschitz_boundary H := by
  intro p hp
  rw [hH] at hp ⊢
  have hcj : Continuous fun x : E n => x j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hopen : IsOpen {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} := by
    change IsOpen (Metric.ball (0 : E n) 2 ∩ {x | 0 < x j})
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)
  have hnot : p ∉ {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} := by
    have h := hp
    rw [hopen.frontier_eq] at h
    exact h.2
  have hcl : ‖p‖ ≤ 2 ∧ 0 ≤ p j := by
    have hsub : closure {x ∈ Metric.ball (0 : E n) 2 | 0 < x j} ⊆ {x : E n | ‖x‖ ≤ 2 ∧ 0 ≤ x j} :=
      closure_minimal (fun x hx => ⟨(mem_ball_zero_iff.1 hx.1).le, hx.2.le⟩)
        ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hcj))
    exact hsub (frontier_subset_closure hp)
  have hcoord : ∀ x : E n, |x j| ≤ ‖x‖ := fun x => by
    have := PiLp.norm_apply_le (x := x) (i := j)
    rwa [Real.norm_eq_abs] at this
  rcases lt_or_eq_of_le hcl.2 with hpj | hpj
  · have hp2 : ‖p‖ = 2 :=
      le_antisymm hcl.1 (not_lt.1 fun h => hnot ⟨mem_ball_zero_iff.2 h, hpj⟩)
    have hfr : p ∈ frontier (Metric.ball (0 : E n) 2) := by
      rw [frontier_ball _ two_ne_zero, mem_sphere_zero_iff_norm]; exact hp2
    obtain ⟨r, hr, Q, φ, hφ0, Kφ, hL, hiff⟩ :=
      PaperFormalization.Internal.section2_ball_has_lipschitz_boundary (0 : E n) 2 p hfr
    refine ⟨min r (p j / 2), lt_min hr (by linarith), Q, φ, hφ0, Kφ,
      hL.mono (Metric.ball_subset_ball (min_le_left _ _)), fun y t hy ht => ?_⟩
    have hy1 : ‖y‖ < r := lt_of_lt_of_le hy (min_le_left _ _)
    have ht1 : |t| < r := lt_of_lt_of_le ht (min_le_left _ _)
    have hy2 : ‖y‖ < p j / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have ht2 : |t| < p j / 2 := lt_of_lt_of_le ht (min_le_right _ _)
    rw [← hiff y t hy1 ht1]
    have hzj : 0 < (p + Q.symm (WithLp.toLp 2 (y, t))) j := by
      have h1 := hcoord (Q.symm (WithLp.toLp 2 (y, t)))
      have h2 : ‖Q.symm (WithLp.toLp 2 (y, t))‖ ≤ ‖y‖ + |t| := by
        rw [LinearIsometryEquiv.norm_map]; exact norm_toLp_le y t
      rw [PiLp.add_apply]
      linarith [(abs_le.1 h1).1]
    exact ⟨fun h => h.1, fun h => ⟨h, hzj⟩⟩
  · rcases lt_or_eq_of_le hcl.1 with hp2 | hp2
    · refine ⟨(2 - ‖p‖) / 2, by linarith, K.symm, fun _ => 0, rfl, 0,
        (LipschitzWith.const (0 : ℝ)).lipschitzOnWith, fun y t hy ht => ?_⟩
      rw [LinearIsometryEquiv.symm_symm]
      have hzj : (p + K (WithLp.toLp 2 (y, t))) j = t := by
        rw [PiLp.add_apply, hK, ← hpj, zero_add]
      have hzn : ‖p + K (WithLp.toLp 2 (y, t))‖ < 2 := by
        have h1 := norm_add_le p (K (WithLp.toLp 2 (y, t)))
        rw [LinearIsometryEquiv.norm_map] at h1
        have h2 := norm_toLp_le y t
        linarith
      constructor
      · rintro ⟨-, h⟩
        rw [hzj] at h
        exact h
      · intro h
        exact ⟨mem_ball_zero_iff.2 hzn, by rw [hzj]; exact h⟩
    · exact corner_chart j K.symm p hp2 hpj.symm

end PaperFormalization.Internal.GT836V11

end
