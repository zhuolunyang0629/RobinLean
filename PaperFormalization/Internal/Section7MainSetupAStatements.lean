module

public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Internal.Section7MainStatementsSetup
public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainStatementsPkg
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Theorem 1.2, setup core: contracts of the parts

Split of `t7_setup_core_of_nodes_statement` into six parts; the composition is `section7_t7_setup_core_of_parts` (`Section7MainSetupA.lean`).

* uniform geometry `t7_setupA_geo_of_geometry_statement`: the unit-configuration geometry ⇒ `M`, `c₁` uniform in the frame and graphs (ball locality).
* affine coefficients `t7_setupA_aff_statement`: input-free algebra of the affine coefficients at `μ = 1`, `gᵢ(0) = 0`.
* Lemma 5.6 part `t7_setupA_l56_statement`: Lemma 5.6 instantiated for the unit configuration, the face-datum identification of `g`,
  and the package `t7_l56_package` for every admissible linear part `s`.
* Lemma 5.5 part `t7_setupA_l55_statement`: Lemma 5.5 (general clause) and the Section 2 inclusion Hölder estimate (`section2_inclusion_holder_statement`) give the inclusion representative.
* the `L^∞` bound `t7_setupA_linf_statement`: `|v| ≤ 5` on `U` (L∞ bound, `‖x₁‖_{L∞(∂B₅)} ≤ 5`).
* the normalized-datum Hölder bound `t7_setupA_gnew_statement`: `C^{0,1/2}` bound of the normalized datum `gNew` (the affine-coefficient statement after scaling). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The normalized datum `gNew` of Lemma 5.6 (the `let` of `section5_physical_reduction_statement`, with the graphs
`h` passed as plain functions). -/
noncomputable def t7aGNew {d : ℕ} (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun i t => g i t - (section5AffineCoefficients ε μ γ hε hμ hγ g hg).1 -
    inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 t -
    (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2 * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
    γ * ((if i = 0 then -inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (gradient (h i) t) +
        (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2
      else inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (gradient (h i) t) -
        (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2) /
      Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))

/-- Uniform geometry. The uniform part of the unit-configuration geometry at `R₀ = 1/2`: `M` and `c₁` chosen before the frame and the graphs. -/
def t7_setupA_geo_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∃ (M : Fin 2 → ℝ) (c₁ : ℝ), 0 < c₁ ∧ (∀ i, 0 ≤ M i) ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)),
  t7_frame n hn Q → t7_graphs n (1 / 2) h →
  ∃ c₂ : ℝ, 0 < c₂ ∧ Section3.section3_graph_geometry (1 / 2) c₁ c₂ (fun i => (h i).val) ∧
    ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)

def t7_setupA_geo_of_geometry_statement : Prop := t7_geometry_statement → t7_setupA_geo_statement

/-- Affine coefficients. The affine coefficients at `μ = 1` when `gᵢ(0) = 0`: `A = bN = 0`, `bT = 0` at `γ = 1`,
`bT = −(∇g₀(0) + ∇g₁(0))/(2(γ − 1))` otherwise; `gNew(0) = 0` when `hᵢ(0) = 0`, `Dhᵢ(0) = 0`. Input-free. -/
def t7_setupA_aff_statement : Prop :=
  ∀ (d : ℕ) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) 0), (∀ i, g i 0 = 0) →
  (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).1 = 0 ∧
  (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.2 = 0 ∧
  (γ = 1 → (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 = 0) ∧
  (γ ≠ 1 → (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 =
    (-1 / (2 * (γ - 1))) • (gradient (g 0) 0 + gradient (g 1) 0)) ∧
  ∀ h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ i, h i 0 = 0 ∧ HasFDerivAt (h i) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
    ∀ i, t7aGNew ε 1 γ hε one_pos hγ g hg h i 0 = 0

/-- Lemma 5.6 part. Lemma 5.6 for the unit configuration (`a = 0`, `μ = 1`, `R₀ = 1/2`, `f = x₁`), constants after `γ, k`:
given an inclusion representative `vM` (continuous on `closure Dᵢ`, `C¹` on `Dᵢ`, `sup |DvM| ≤ L`), the datum `g` is
`vM ∘ faceᵢ` (the face-datum identification) and `C L`-Lipschitz; the local solution `w = u₊ − affine`, and the package `t7_l56_package`
holds for every linear part `s` that is `0` off resonance and makes the resonance identity `C'|t|^{1+β'}`-small. -/
def t7_setupA_l56_statement : Prop :=
  section5_physical_reduction_statement → t7_geometry_statement → t7_setupA_geo_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ (β : ℝ≥0) (C : ℝ), 0 < β ∧ (β : ℝ) ≤ 1 ∧ 0 < C ∧
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) (1 / 2)),
  t7_frame n hn Q → t7_graphs n (1 / 2) h →
  ∀ (ε : ℝ) (hε : 0 < ε) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < 1 / 4 → t7Sol n hn γ k ε u →
  ∀ (vM : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
    (∀ i, ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))))) →
    vM =ᵐ[volume.restrict ((t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ i, ContDiffOn ℝ 1 vM (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) →
    (∀ i, Section3.section3SupNorm (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤ ENNReal.ofReal L) →
  ∃ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g i t = vM (t7Lift n t ((if i = 0 then ε / 2 else -ε / 2) + (if i = 0 then t7hgr ‖t‖ else -t7hgr ‖t‖)))) ∧
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2), |g i t - g i t'| ≤ C * L * ‖t - t'‖) ∧
    ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
      (hl : Geometry.has_lipschitz_boundary W) (w : ↥(Sobolev.h1_subspace W)),
      (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ 0 Q ε (1 / 2) (fun i => (h i).val) 0 (1 / 2) ∧
      Section3.section3_is_local_robin_solution n hn W hb hl 0 Q ε (1 / 2) γ (fun i => (h i).val)
        (t7aGNew ε 1 γ hε one_pos hγ g hg (fun i => (h i).val)) w ∧
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w.val.fst x = u.val.fst.fst x - ((section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).1 +
          inner ℝ (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 (Q x).fst +
          (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.2 * (Q x).snd)) ∧
      ∀ (s : EuclideanSpace ℝ (Fin (n - 1))) (β' : ℝ≥0) (C' : ℝ), β' ≤ β → C ≤ C' →
        (γ ≠ 1 → s = 0) →
        (γ = 1 → ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
          |-γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0) + γ⁻¹ * inner ℝ s t| ≤ C' * ‖t‖ ^ (1 + (β' : ℝ))) →
        t7_l56_package n hn (1 / 2) 1 γ ε β' C' zero_lt_one hγ hε 0 Q h W w s

/-- Lemma 5.5 part. Lemma 5.5 (general clause, `γ₀ := γ`) and the Section 2 inclusion Hölder estimate (`section2_inclusion_holder_statement`) for the unit configuration: an inclusion
representative continuous on `closure Dᵢ`, `C¹` on `Dᵢ`, with the ε-uniform bound `sup |DvM| + [DvM]_β ≤ L`. -/
def t7_setupA_l55_statement : Prop :=
  section5_uniform_holder_statement → section2_inclusion_holder_statement → t7_geometry_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ), 1 ≤ γ → ∀ (k : Fin 2 → ℝ), (∀ i, 0 < k i) →
  ∃ (β : ℝ≥0) (L : ℝ), 0 < β ∧ (β : ℝ) ≤ 1 ∧ 0 ≤ L ∧
  ∀ (ε : ℝ) (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  ε < 1 / 4 → t7Sol n hn γ k ε u →
  ∃ vM : EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ i, ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))))) ∧
    vM =ᵐ[volume.restrict ((t7D n hn ε 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ t7D n hn ε 1)] (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    (∀ i, ContDiffOn ℝ 1 vM (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ i, Section3.section3SupNorm (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) +
      Section3.section3HolderSeminorm β (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤ ENNReal.ofReal L

/-- The `L^∞` bound. `|v| ≤ 5` on `U` for a continuous representative (`section2_linf_bound_of_robin_solution`,
`|x₁| ≤ 5` on `∂B₅`). Input-free. -/
def t7_setupA_linf_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1))),
  t7Sol n hn γ k ε u →
  ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn v (t7U n hn ε) →
    v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    ∀ x ∈ t7U n hn ε, |v x| ≤ 5

/-- The normalized-datum Hölder bound. `C^{0,1/2}` bound of `gNew` on `ball 0 (1/2)` at `μ = 1` for an `L`-Lipschitz datum with `gᵢ(0) = 0`
(the affine-coefficient statement applied to `g / max 1 L`; `C` after `γ, σ, M`). Input-free. -/
def t7_setupA_gnew_statement : Prop :=
  ∀ (d : ℕ) (γ : ℝ) (hγ : 0 < γ) (σ : ℝ≥0) (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε L : ℝ) (hε : 0 < ε), 0 ≤ L →
  ∀ (h : Fin 2 → Section4.section4C2Graph d (1 / 2)) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  (∀ i, g i 0 = 0) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
    |g i t - g i t'| ≤ L * ‖t - t'‖) →
  ∀ i, Section3.section3HolderNorm (1 / 2 : ℝ≥0) (Metric.ball 0 (1 / 2))
    (t7aGNew ε 1 γ hε one_pos hγ g hg (fun i => (h i).val) i) ≤ ENNReal.ofReal (C * (L + 1))

end PaperFormalization.Internal

end
