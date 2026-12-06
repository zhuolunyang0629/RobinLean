module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section7MainStatementsIF
public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Theorem 1.2: statements of intermediate claims (Section7MainStatementsGeo)

Geometry (the ball-regularity statement, the unit-configuration geometry) and the Lemma 7.3 consumers (the pointwise sign bound, the representative statement, the baseline bound, the path estimate, the face estimate).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
Definitions only; nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The ball-regularity statement. Balls: `C^{1,1}` boundary, `C^{2,σ}` graph charts at every boundary point (the `hB_c2σ` format of
Lemmas 5.5/5.6), and finite `C^{2,σ}` norm of the cap `ρ − √(ρ² − |y|²)` on `ball 0 R₀`, `R₀ < ρ`. -/
def t7_ball_regularity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0), 0 < σ → σ < 1 → ∀ (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
    Geometry.has_c11_boundary (⟨Metric.ball c ρ, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ∧
    (∀ x ∈ frontier (Metric.ball c ρ),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ Metric.ball c ρ ↔ q.val y < z)) ∧
    ∀ (R₀ : ℝ), 0 < R₀ → R₀ < ρ → ∀ q : Section4.section4C2Graph (n - 1) R₀,
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, q.val y = ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) →
      Section4.section4C2HolderNorm σ q < ⊤

/-- The unit-configuration geometry. The unit configuration satisfies the whole hypothesis block of Lemmas 5.5/5.6 with
`B = t7B`, the frame `Q x = (x′, xₙ)`, graphs `±h(|t|)` on `ball 0 R₀` (`R₀ < 1`), `a = 0`, μ = 1, for every
`ε ∈ (0, 1/4)`; frames and graphs exist. -/
def t7_geometry_statement : Prop :=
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
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  t7_frame n hn Q → t7_graphs n R₀ h →
  ∃ (M : Fin 2 → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ (∀ i, 0 ≤ M i) ∧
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

/-- The unit-configuration geometry from the ball-regularity statement. -/
def t7_geometry_of_regularity_statement : Prop :=
  t7_ball_regularity_statement → t7_geometry_statement

/-- The pointwise sign bound. Lemma 7.3's a.e. bounds hold pointwise for continuous representatives, up to the boundary
of each inclusion: `v ≥ x₁` / `≤ x₁` on `U ∩ {x₁ ≷ 0}`, `vM ≥ x₁/(1+kᵢγ)` / `≤` on `closure Dᵢ ∩ {x₁ ≷ 0}`. -/
def t7_pointwise_linear_statement : Prop :=
  linear_lower_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < 1 / 4 → t7Sol n hn γ k ε u →
  (∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    ∀ x ∈ t7U n hn ε, (0 ≤ x (t7i1 n hn) → x (t7i1 n hn) ≤ v x) ∧
      (x (t7i1 n hn) ≤ 0 → v x ≤ x (t7i1 n hn))) ∧
  (∀ vM : EuclideanSpace ℝ (Fin n) → ℝ, (∀ i, ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))))) →
    vM =ᵐ[volume.restrict ((t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    ∀ i, ∀ x ∈ closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
      (0 ≤ x (t7i1 n hn) → x (t7i1 n hn) / (1 + k i * γ) ≤ vM x) ∧
      (x (t7i1 n hn) ≤ 0 → vM x ≤ x (t7i1 n hn) / (1 + k i * γ)))

/-- The representative statement. The `C¹` representative of `u₊` on `U` (every γ > 0), from Lemma 5.5's general clause (γ₀ := γ). -/
def t7_rep_statement : Prop :=
  section5_uniform_holder_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < 1 / 4 → t7Sol n hn γ k ε u →
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) ∧
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ)

def t7_rep_of_geometry_statement : Prop := t7_geometry_statement → t7_rep_statement

/-- The baseline bound. For γ ≥ 1 and every `r > 0`: `sup_{Ω_r} |∇v| ≥ 1` (segment `s e₁`, `v ≥ s`, `v(0) = 0`). -/
def t7_baseline_statement : Prop :=
  linear_lower_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  0 < ε → ε < 1 / 4 → t7Sol n hn γ k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  ∀ r : ℝ, 0 < r → ENNReal.ofReal 1 ≤ Section3.section3SupNorm (t7narrow n hn ε r) (fderiv ℝ v)

def t7_baseline_of_sign_statement : Prop := t7_pointwise_linear_statement → t7_baseline_statement

/-- The path estimate. A `C¹` function on `U` vanishing on `{x₁ = 0}`: its value at a gap point
over `|t| ≤ 4√ε` is controlled by `10√ε · sup_{Ω_{5√ε}} |∇v|`. Input-free. -/
def t7_path_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε : ℝ), 0 < ε → ε < 1 / 64 →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 v (t7U n hn ε) →
  (∀ x ∈ t7U n hn ε, x (t7i1 n hn) = 0 → v x = 0) →
  ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖t‖ ≤ 4 * Real.sqrt ε → |z| < ε / 2 + t7hgr ‖t‖ →
  ENNReal.ofReal (|v (t7Lift n t z)| / (10 * Real.sqrt ε)) ≤
    Section3.section3SupNorm (t7narrow n hn ε (5 * Real.sqrt ε)) (fderiv ℝ v)

/-- The face estimate. With the uniform `C^{1,β}` bound `L` of the inclusion representative (Lemma 5.5) and
Lemma 7.3: the face datum `gᵢ = vM ∘ faceᵢ` satisfies `gᵢ(0) = 0`, `∂₁gᵢ(0) ≥ 1/(1+kᵢγ)` (est:g_x1_lower), `|Dgᵢ(0)| ≤ K` and the
first-order Taylor bound `|gᵢ(t) − gᵢ(0) − Dgᵢ(0)t| ≤ K|t|^{1+β}`, `K = K(L, β)` uniform in ε. -/
def t7_face_datum_statement : Prop :=
  linear_lower_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ) (β : ℝ≥0) (L : ℝ), 0 < β → (β : ℝ) ≤ 1 → 0 ≤ L →
  ∃ K : ℝ, 0 ≤ K ∧
  ∀ (ε : ℝ) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < 1 / 64 → t7Sol n hn γ k ε u →
  ∀ vM : EuclideanSpace ℝ (Fin n) → ℝ, (∀ i, ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))))) →
    vM =ᵐ[volume.restrict ((t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ i, ContDiffOn ℝ 1 vM (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) →
    (∀ i, Section3.section3SupNorm (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) +
      Section3.section3HolderSeminorm β (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤ ENNReal.ofReal L) →
  ∀ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g i t = vM (t7Lift n t ((if i = 0 then ε / 2 else -ε / 2) + (if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖)))) →
    (∀ i, g i 0 = 0) ∧
    (∀ i, DifferentiableAt ℝ (g i) 0 →
      1 / (1 + k i * γ) ≤ fderiv ℝ (g i) 0 (EuclideanSpace.single (t7j1 n hn) (1 : ℝ))) ∧
    (∀ i, DifferentiableAt ℝ (g i) 0 → ‖fderiv ℝ (g i) 0‖ ≤ K) ∧
    ∀ i, DifferentiableAt ℝ (g i) 0 → ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      |g i t - g i 0 - fderiv ℝ (g i) 0 t| ≤ K * ‖t‖ ^ (1 + (β : ℝ))

def t7_face_datum_of_sign_statement : Prop := t7_pointwise_linear_statement → t7_face_datum_statement

end PaperFormalization.Internal

end
