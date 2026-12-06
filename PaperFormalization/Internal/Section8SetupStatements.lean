module

public import PaperFormalization.Internal.Section8StatementsLocal

/-! # Section 8 thin-regime setup: sub-statements

Sub-statements of `A52.s8_thin_setup_of_nodes_statement`,
modelled on the constant-γ setup (`section5_main_thin_setup_of_nodes`) and the Lemma 5.6 internals.

* `s8AffineCoeff`, `s8AffineDatum`: the Γ-weighted affine coefficients `(A, b′, bₙ)` and the subtracted face datum
  `gNew` (the formula of `s8_affine_bridge_statement`). `bₙ = (g₀(0) − g₁(0))/(ε + Γ₀(0) + Γ₁(0))`, `A = g₀(0) − bₙ(ε/2 + Γ₀(0))`, and off
  resonance `b′ = −(2μ − 2γ̄⁻¹)⁻¹(Σ Γᵢ(0)⁻¹∇gᵢ(0) − bₙ(Γ₀(0)⁻¹∇Γ₀(0) − Γ₁(0)⁻¹∇Γ₁(0)))`, `b′ = 0` at `μγ̄ = 1`.
* `s8_affine_coefficients_statement`: `gNewᵢ(0) = 0` and the cancellation identity (pattern
  `section5_affine_coefficient_cancellation`).
* `s8_affine_datum_bounds_statement`: coefficient bounds and Lipschitz / θ-Hölder bounds of `gNew`
  (pattern `affine_datum_lipschitz_statement`; `‖b′‖ ≤ C(L + 1)` because of the `bₙ∇Γ` term).
* `s8_affine_forcing_bounds_statement`: the datum forcing `G₂ = −Σ Γᵢ⁻¹ sᵢ gNewᵢ` is `O(|t|^{1+β})` off
  resonance and `O((1/k₀ + 1/k₁ + |bₙ|)|t|)` at `μγ̄ = 1` (pattern `section5_affine_forcing_bounds`).
* `s8_reduced_package_statement` (from the variable reduced equation by `s8_reduced_package_of_nodes_statement`): the package form of
  the reduced equation — the `G₂` bounds give `s8Pkg` with `G̃₁ = G₁`, `G̃₂ = G₂` (pattern `section5_l56_forcing_package`).
* `s8_setup_sym_statement`: the symmetric add-on with the Γ-weighted coefficients (pattern `section5_setup_sym`).

Proof-free. Namespace `PaperFormalization.Internal.A52` (the namespace of the Section 8 statements). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal.A52

/-! ## Γ-weighted affine coefficients and the subtracted datum -/

/-- Γ-weighted affine coefficients `(A, (b′, bₙ))` (with `γ → Γᵢ(0)`). -/
noncomputable def s8AffineCoeff {d : ℕ} (ε μ γbar : ℝ) (Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) :=
  letI : Decidable (μ * γbar = 1) := Classical.propDecidable (μ * γbar = 1)
  (g 0 0 - (g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0) * (ε / 2 + Γ 0 0),
    ((if μ * γbar = 1 then 0 else
        (-(2 * μ - 2 * γbar⁻¹)⁻¹) • ((Γ 0 0)⁻¹ • gradient (g 0) 0 + (Γ 1 0)⁻¹ • gradient (g 1) 0 -
          ((g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)) •
            ((Γ 0 0)⁻¹ • gradient (Γ 0) 0 - (Γ 1 0)⁻¹ • gradient (Γ 1) 0))),
      (g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0)))

/-- The subtracted face datum `gNew` of the affine bridge for the coefficients `(A, bₙ, b′)`. -/
noncomputable def s8AffineDatum {d : ℕ} (ε A bn : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (Γ g h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g i t - A - inner ℝ b t - bn * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
    Γ i t * ((if i = 0 then -inner ℝ b (gradient (h i) t) + bn
      else inner ℝ b (gradient (h i) t) - bn) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))

/-! ## The sub-statements -/

/-- Coefficient cancellation. `gNewᵢ(0) = 0` and the Γ-weighted cancellation identity
`Σ Γᵢ(0)⁻¹∇gᵢ(0) − bₙ(Γ₀(0)⁻¹∇Γ₀(0) − Γ₁(0)⁻¹∇Γ₁(0)) + (2μ − 2γ̄⁻¹)b′ = 0` off resonance. Input-free. -/
def s8_affine_coefficients_statement : Prop :=
  ∀ (d : ℕ) (ε μ γbar : ℝ) (Γ g h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
  0 < ε → 0 < γbar → 0 < Γ 0 0 → 0 < Γ 1 0 →
  (∀ i, h i 0 = 0 ∧ HasFDerivAt (h i) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  let c := s8AffineCoeff ε μ γbar Γ g
  (∀ i, s8AffineDatum ε c.1 c.2.2 c.2.1 Γ g h i 0 = 0) ∧
  (μ * γbar ≠ 1 →
    (Γ 0 0)⁻¹ • gradient (g 0) 0 + (Γ 1 0)⁻¹ • gradient (g 1) 0 -
      c.2.2 • ((Γ 0 0)⁻¹ • gradient (Γ 0) 0 - (Γ 1 0)⁻¹ • gradient (Γ 1) 0) +
      (2 * μ - 2 * γbar⁻¹) • c.2.1 = 0) ∧
  (μ * γbar = 1 → c.2.1 = 0)

/-- Datum bounds. Coefficient bounds and Lipschitz / θ-Hölder bounds for `gNew` (C after `γ̄`, depends on
`|μγ̄ − 1|⁻¹` off resonance; pattern `affine_datum_lipschitz_statement`). Input-free. -/
def s8_affine_datum_bounds_statement : Prop :=
  ∀ (d : ℕ) (R₀ μ γ₀ Λ γbar : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ),
  0 < μ → 0 < γ₀ → 0 < R₀ → θ ≤ 1 → (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε L : ℝ), 0 < ε → 0 ≤ L →
  ∀ (h : Fin 2 → Section4.section4C2Graph d R₀) (Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
  s8FaceBonding R₀ γ₀ Λ Γ → γbar = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) →
  (∀ i, DifferentiableAt ℝ (g i) 0) →
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |g i t| ≤ 1) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
    |g i t - g i t'| ≤ L * ‖t - t'‖) →
  let c := s8AffineCoeff ε μ γbar Γ g
  let gNew := s8AffineDatum ε c.1 c.2.2 c.2.1 Γ g (fun i => (h i).val)
  |c.1| ≤ 1 ∧ ‖c.2.1‖ ≤ C * (L + 1) ∧ |c.2.2| ≤ C ∧
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
    |gNew i t - gNew i t'| ≤ C * (L + 1) * ‖t - t'‖) ∧
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R₀) (gNew i) ≤ ENNReal.ofReal (C * (L + 1)))

/-- Forcing bounds. The datum forcing `G₂ = −Σ Γᵢ⁻¹ sᵢ gNewᵢ` after the Γ-weighted subtraction: `O(|t|^{1+β})` when
`μγ̄ ≠ 1` (coefficient cancellation, `∇²(h₀ − h₁)(0) = 2μI`, `C^{1,β}` data, `C¹,¹` Γ), `O((1/k₀ + 1/k₁ + |bₙ|)|t|)` when
`μγ̄ = 1` (pattern `section5_affine_forcing_bounds`). Input-free. -/
def s8_affine_forcing_bounds_statement : Prop :=
  ∀ (d : ℕ) (R μ γ₀ Λ γbar k₀ K : ℝ) (hR : 0 < R) (hμ : 0 < μ)
    (σ β : ℝ≥0) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < γ₀ → 0 < β → β ≤ σ → 0 < k₀ → 0 ≤ K →
  ∀ M : Fin 2 → ℝ, (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 < ε →
  ∀ (h : Fin 2 → Section4.section4C2Graph d R) (Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin 2 → ℝ), (∀ i, k₀ ≤ k i) →
  s8FaceBonding R γ₀ Λ Γ → γbar = 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹) →
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
  (∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R)) →
  (∀ i, |g i 0| ≤ K) →
  (∀ i, Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (g i)) +
    Section3.section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ (g i)) ≤ ENNReal.ofReal (K / k i)) →
  let c := s8AffineCoeff ε μ γbar Γ g
  let gNew := s8AffineDatum ε c.1 c.2.2 c.2.1 Γ g (fun i => (h i).val)
  let s : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
    (μ * γbar ≠ 1 → |-(Γ 0 t)⁻¹ * s 0 t * gNew 0 t - (Γ 1 t)⁻¹ * s 1 t * gNew 1 t| ≤
      C * ‖t‖ ^ (1 + (β : ℝ))) ∧
    (μ * γbar = 1 → |-(Γ 0 t)⁻¹ * s 0 t * gNew 0 t - (Γ 1 t)⁻¹ * s 1 t * gNew 1 t| ≤
      C * (1 / k 0 + 1 / k 1 + |c.2.2|) * ‖t‖)

/-- Package form of the reduced equation (same binders as `s8_reduced_equation_statement`): for every variable local
solution whose datum forcing `G₂` obeys the two `s8Pkg` bounds, `s8Pkg` holds with `G̃₁ = G₁`, `G̃₂ = G₂`
(`vbar` from `(b, Db)`; the `G̃₁` bound has the free extra `|t|²`). Input-free. -/
def s8_reduced_package_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ : ℝ) (_hγ₀ : 0 < γ₀)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (hε : 0 < ε) (μ c₁ c₂ : ℝ) (hμ : 0 < μ), 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val) →
  (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R ∧
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
  ∀ (β : ℝ≥0) (C' κ₂ : ℝ), C ≤ C' →
  let γbar : ℝ := 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)
  let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    (μ * γbar ≠ 1 → |-(Γ 0 t)⁻¹ * s 0 t * g 0 t - (Γ 1 t)⁻¹ * s 1 t * g 1 t| ≤ C' * ‖t‖ ^ (1 + (β : ℝ))) ∧
    (μ * γbar = 1 → |-(Γ 0 t)⁻¹ * s 0 t * g 0 t - (Γ 1 t)⁻¹ * s 1 t * g 1 t| ≤ κ₂ * ‖t‖)) →
  s8Pkg n hn R μ γbar ε β C' κ₂ hμ hε a Q h W u Γ

/-- The package form from the variable reduced equation. -/
def s8_reduced_package_of_nodes_statement : Prop :=
  s8_reduced_equation_statement → s8_reduced_package_statement

/-- Symmetric add-on with the Γ-weighted coefficients: copy of the statement of `section5_setup_sym`
with `section5AffineCoefficients ε μ γ hε hμ hγ g hg ↦ s8AffineCoeff ε μ γbar Γ g` (odd face data give
`gᵢ(0) = 0`, hence `A = bₙ = 0` and `b′ ∥ e_j`; no evenness of Γ is needed). Input-free. -/
def s8_setup_sym_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (σ : ℝ≥0) (hσ1 : σ ≤ 1)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (R₀ c₁ c₂ ε μ γbar : ℝ), 0 < R₀ → 0 < c₁ → 0 < c₂ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀),
  Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val) →
  closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0} →
  (∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  ∀ (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n))),
  (∀ i, D i =
    (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n)))) →
  (∀ i, IsOpen (D i)) →
  ∀ (U W : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
  Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U →
  (∀ i, Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i ∩ U = ∅) → W ⊆ U →
  ∀ (uP uM vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ), ContinuousOn vPlus U →
  vPlus =ᵐ[volume.restrict U] uP →
  (∀ i, ContinuousOn vM (closure (D i))) → vM =ᵐ[volume.restrict (D 0 ∪ D 1)] uM →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ), (∀ i, DifferentiableAt ℝ (g i) 0) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    g i t = vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) →
  ∀ (j : Fin (n - 1)),
  let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))
  (∀ x, x ∈ U ↔ refl x ∈ U) →
  (∀ᵐ x ∂volume.restrict U, uP (refl x) = -uP x) →
  (∀ᵐ x ∂volume.restrict (D 0 ∪ D 1), uM (refl x) = -uM x) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
    (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) ∧
  (s8AffineCoeff ε μ γbar Γ g).1 = 0 ∧ (s8AffineCoeff ε μ γbar Γ g).2.2 = 0 ∧
  (∀ x ∈ W,
    vPlus (refl x) - ((s8AffineCoeff ε μ γbar Γ g).1 +
      inner ℝ (s8AffineCoeff ε μ γbar Γ g).2.1 (Q (refl x - a)).fst +
      (s8AffineCoeff ε μ γbar Γ g).2.2 * (Q (refl x - a)).snd) =
    -(vPlus x - ((s8AffineCoeff ε μ γbar Γ g).1 +
      inner ℝ (s8AffineCoeff ε μ γbar Γ g).2.1 (Q (x - a)).fst +
      (s8AffineCoeff ε μ γbar Γ g).2.2 * (Q (x - a)).snd)))

end PaperFormalization.Internal.A52

end
