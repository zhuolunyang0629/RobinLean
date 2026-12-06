module

public import PaperFormalization.Internal.Section7MainGeoCCap
public import PaperFormalization.Internal.Section7MainGeoCSets
public import PaperFormalization.Internal.Section7MainGeoCNorms
public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section2BallLipschitz

/-! # Geometry of the unit configuration

`section7_t7_geometry_of_regularity: t7_geometry_of_regularity_statement` (the ball-regularity statement → the unit-configuration geometry), via the stronger uniform
form `t7_geometry_uniform_statement` (the constants `M, c₁, c₂` are chosen before `∀ Q h`). -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

open PaperFormalization.Section5

namespace PaperFormalization.Internal

section

/-- The unit-configuration geometry, `R₀`-block: constants `M, c₁, c₂` chosen before the frame and the graphs (uniform form). -/
theorem section7_geoC_constants (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (hR₀1 : R₀ < 1) :
  ∃ (M : Fin 2 → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ i, 0 ≤ M i) ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  t7_frame n hn Q → t7_graphs n R₀ h →
    Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val) ∧
    (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) ∧
    section5_quadratic_gap hR₀ 1 one_pos σ hσ hσ_lt h ∧
    (∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆ frontier (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ∀ z : ℝ, Q x = WithLp.toLp 2 (t, z) ↔ x = t7Lift n t z) ∧
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) =
        (fun x => (0 : EuclideanSpace ℝ (Fin n)) + x + (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Section3.section3GapSet Set.univ 0 Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ t7U n hn ε := by
  have hf : ∀ i, ContDiffOn ℝ 3 (section7_geoC_sgr (n - 1) i) (Metric.ball 0 1) :=
    fun i => section7_geoC_sgr_contDiffOn i
  have h2 : ∀ i, section7_geoC_c2Norm σ R₀ (section7_geoC_sgr (n - 1) i) < ⊤ :=
    fun i => section7_geoC_c2Norm_lt_top hR₀1 hσ_lt.le (hf i)
  have h1 : (∑ i, section7_geoC_c11Norm R₀ (section7_geoC_sgr (n - 1) i)) < ⊤ :=
    ENNReal.sum_lt_top.2 (fun i _ => section7_geoC_c11Norm_lt_top hR₀1 (hf i))
  refine ⟨fun i => (section7_geoC_c2Norm σ R₀ (section7_geoC_sgr (n - 1) i)).toReal, 1,
    (∑ i, section7_geoC_c11Norm R₀ (section7_geoC_sgr (n - 1) i)).toReal + 1, one_pos,
    by positivity, fun i => ENNReal.toReal_nonneg, ?_⟩
  intro Q h hQ hh
  refine ⟨⟨fun i => ?_, fun y hy => ?_, ?_⟩, fun i => ?_,
    section7_geoC_quadratic_gap hR₀ hR₀1 σ hσ hσ_lt h hh,
    fun i => section7_geoC_faces hR₀1 hQ h hh i, section7_geoC_frame_iff hQ,
    fun ε hε hε4 => ⟨fun i => section7_geoC_D_image hQ i, section7_geoC_gapSet_sub hε hε4 hR₀1 hQ h hh⟩⟩
  · exact ⟨(section7_geoC_graph_zero hR₀ hR₀1.le _ i (hh i)).1,
      (section7_geoC_graph_zero hR₀ hR₀1.le _ i (hh i)).2, (h i).2.of_le one_le_two⟩
  · show 1 * ‖y‖ ^ 2 ≤ (h 0).val y - (h 1).val y
    rw [hh 0 y hy, hh 1 y hy]
    simp only [section7_geoC_fin_one_ne_zero, ↓reduceIte]
    obtain ⟨-, -, halg⟩ :=
      section7_geoC_cap_alg (norm_nonneg y) ((mem_ball_zero_iff.1 hy).trans hR₀1)
    nlinarith [sq_nonneg (1 - Real.sqrt (1 - ‖y‖ ^ 2))]
  · have e : ∀ i, section7_geoC_c11Norm R₀ (h i).val =
        section7_geoC_c11Norm R₀ (section7_geoC_sgr (n - 1) i) :=
      fun i => section7_geoC_c11Norm_eq (hh i)
    show ∑ i : Fin 2, section7_geoC_c11Norm R₀ (h i).val ≤ _
    rw [Finset.sum_congr rfl fun i _ => e i]
    calc _ = ENNReal.ofReal (∑ i, section7_geoC_c11Norm R₀ (section7_geoC_sgr (n - 1) i)).toReal :=
          (ENNReal.ofReal_toReal h1.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [section7_geoC_c2HolderNorm_eq σ (h i) (f := section7_geoC_sgr (n - 1) i) (hh i),
      ENNReal.ofReal_toReal (h2 i).ne]

end

section

/-- The unit-configuration geometry, `ε`-block (inclusions `Dᵢ = B₁(±(1+ε/2)eₙ)`). -/
theorem section7_geoC_eps_block (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ i, Geometry.has_lipschitz_boundary (t7D n hn ε i)) ∧
    (∀ i, IsConnected (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (t7Ω n : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1,
      ∀ y ∈ frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) ∧
    (∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (t7D n hn ε 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y) :=
  ⟨fun _ => section2_ball_has_lipschitz_boundary _ _,
    fun _ => (convex_ball _ _).isConnected (Metric.nonempty_ball.2 one_pos),
    fun i => section7_geoC_D_inside hε hε4 i, section7_geoC_clearance hε hε4,
    section7_geoC_gap n hn hε⟩

/-- The unit-configuration geometry, `σ, R₀`-block before the constants: charts of the reference shapes and existence of graphs. -/
theorem section7_geoC_charts_graphs (hGR : t7_ball_regularity_statement) (n : ℕ) (hn : 2 ≤ n)
    (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1) (R₀ : ℝ) (hR₀1 : R₀ < 1) :
  (∀ i, ∀ x ∈ frontier (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z)) ∧
  (∃ h : Fin 2 → Section4.section4C2Graph (n - 1) R₀, t7_graphs n R₀ h) :=
  ⟨fun i x hx => (hGR n hn σ hσ hσ_lt ((if i = 0 then (1 : ℝ) else -1) • t7eN n hn) 1 one_pos).2.1 x hx,
    ⟨fun i => ⟨section7_geoC_sgr (n - 1) i, ((section7_geoC_sgr_contDiffOn i).of_le (by norm_num)).mono
      (Metric.ball_subset_ball hR₀1.le)⟩, fun _ _ _ => rfl⟩⟩

/-- The unit-configuration geometry, uniform variant: `∃ M c₁ c₂` before `∀ Q h`. -/
def t7_geometry_uniform_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
  (∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ), t7_frame n hn Q) ∧
  Bornology.IsBounded (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) ∧ IsConnected (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) ∧
  Geometry.has_c11_boundary (t7Ω n) ∧ Geometry.has_lipschitz_boundary (t7Ω n) ∧
  (∀ i, Bornology.IsBounded (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧ (∀ i, IsConnected (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧
  closure (t7B n hn 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (t7B n hn 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} ∧
  (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
    (∀ i, Geometry.has_lipschitz_boundary (t7D n hn ε i)) ∧
    (∀ i, IsConnected (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (t7Ω n : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∃ ρ : ℝ, 1 < ρ ∧ ∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1,
      ∀ y ∈ frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y) ∧
    (∀ x ∈ (t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (t7D n hn ε 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)) ∧
  ∀ (σ : ℝ≥0) (hσ : 0 < σ) (hσ_lt : σ < 1) (R₀ : ℝ) (hR₀ : 0 < R₀), R₀ < 1 →
  (∀ i, ∀ x ∈ frontier (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (t7B n hn i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z)) ∧
  (∃ h : Fin 2 → Section4.section4C2Graph (n - 1) R₀, t7_graphs n R₀ h) ∧
  ∃ (M : Fin 2 → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ i, 0 ≤ M i) ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  t7_frame n hn Q → t7_graphs n R₀ h →
    Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val) ∧
    (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) ∧
    section5_quadratic_gap hR₀ 1 one_pos σ hσ hσ_lt h ∧
    (∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆ frontier (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ∀ z : ℝ, Q x = WithLp.toLp 2 (t, z) ↔ x = t7Lift n t z) ∧
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (∀ i, (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) =
        (fun x => (0 : EuclideanSpace ℝ (Fin n)) + x + (if i = 0 then ε / 2 else -ε / 2) •
          Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (t7B n hn i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Section3.section3GapSet Set.univ 0 Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ t7U n hn ε

/-- Uniform version of the unit-configuration geometry from the ball-regularity statement. -/
def t7_geometry_uniform_of_regularity_statement : Prop :=
  t7_ball_regularity_statement → t7_geometry_uniform_statement

/-- Uniform version of the unit-configuration geometry. -/
theorem section7_t7_geometry_uniform_of_regularity : t7_geometry_uniform_of_regularity_statement := by
  intro hGR n hn
  have h05 : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
  have h05' : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  refine ⟨section7_geoC_frame_exists n hn, Metric.isBounded_ball,
    (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by norm_num)),
    (hGR n hn (1 / 2) h05 h05' 0 5 (by norm_num)).1, section2_ball_has_lipschitz_boundary _ _,
    fun _ => Metric.isBounded_ball, fun _ => (convex_ball _ _).isConnected (Metric.nonempty_ball.2 one_pos),
    section7_geoC_contact n hn, section7_geoC_eps_block n hn,
    fun σ hσ hσ_lt R₀ hR₀ hR₀1 => ⟨(section7_geoC_charts_graphs hGR n hn σ hσ hσ_lt R₀ hR₀1).1,
      (section7_geoC_charts_graphs hGR n hn σ hσ hσ_lt R₀ hR₀1).2,
      section7_geoC_constants n hn σ hσ hσ_lt R₀ hR₀ hR₀1⟩⟩

/-- The unit-configuration geometry (non-uniform form): constants after `∀ Q h`. -/
theorem section7_t7_geometry_of_regularity : t7_geometry_of_regularity_statement := by
  intro hGR n hn
  have hU := section7_t7_geometry_uniform_of_regularity hGR n hn
  refine ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1,
    hU.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1, fun σ hσ hσ_lt R₀ hR₀ hR₀1 => ?_⟩
  have hB := hU.2.2.2.2.2.2.2.2.2 σ hσ hσ_lt R₀ hR₀ hR₀1
  refine ⟨hB.1, hB.2.1, fun Q h hQ hh => ?_⟩
  have hC := hB.2.2
  exact ⟨hC.choose, hC.choose_spec.choose, hC.choose_spec.choose_spec.choose,
    hC.choose_spec.choose_spec.choose_spec.1, hC.choose_spec.choose_spec.choose_spec.2.1,
    hC.choose_spec.choose_spec.choose_spec.2.2.1,
    hC.choose_spec.choose_spec.choose_spec.2.2.2 Q h hQ hh⟩

end

end PaperFormalization.Internal

end
