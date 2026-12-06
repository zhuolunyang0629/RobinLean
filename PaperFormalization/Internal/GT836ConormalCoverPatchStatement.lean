module

public import PaperFormalization.Internal.GT836LocalConormalStatement

/-! # The explicit per-point boundary patch proposition (proof-free)

`gt836_v10_boundary_patch_statement` has exactly the data and hypotheses of
`gt836_local_conormal_statement` (the hypothesis text is the same, line for line), with the conclusion
asked on a patch `W ∩ B(p, ρ)` around a graph point `p = a + Q⁻¹(y₀, b y₀)`, `‖y₀‖ < r/(8(M+1))`, and
with an extra radius `ρ` chosen with `C` from `(n, β, r, M)` only. `GT836ConormalCover` derives
`gt836_local_conormal_statement` from it. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)

/-- The explicit per-point boundary patch lemma for the local conormal estimate (the per-point transfer step:
frame → recentre `b̃(y) = b(y₀ + y) − b(y₀)` → conormal chart at radius `r/8` → shrink → boundary jet, flat equation, flat estimate →
transfer through the chart inverse). Same data and hypotheses as `gt836_local_conormal_statement`;
for every graph point `p = a + Q⁻¹(y₀, b y₀)` with `‖y₀‖ < r/(8(M+1))`, `u` has a `C¹`
representative on the patch `W ∩ B(p, ρ)` with the local conormal bound; `ρ` and `C` depend only on `(n, β, r, M)`. -/
def gt836_v10_boundary_patch_statement : Prop :=
  ∀ _hGT : gt836_variable_statement,
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let O := fun n : ℕ => TopologicalSpace.Opens (E n)
  let sigma := fun {n : ℕ} (W : O n) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
      (frontier (W : Set (E n)))
  ∀ (n : ℕ), 2 ≤ n → ∀ (β : NNReal), 0 < β → β < 1 →
  ∀ (r M : ℝ), 0 < r → 0 < M →
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ (W : O n),
  Bornology.IsBounded (W : Set (E n)) → Geometry.has_lipschitz_boundary W →
  ∀ (a : E n), a ∈ frontier (W : Set (E n)) →
  ∀ (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball 0 r) →
  (Section3.section3SupNorm (Metric.ball 0 r) b +
    Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) →
  (∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
    (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t)) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : E n → ℝ),
  let G := frontier (W : Set (E n)) ∩ Metric.ball a r
  let N := Section3.section3SupNorm G q + Section3.section3HolderSeminorm β G q
  ContinuousOn q G → N < ⊤ →
  (∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball a r →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (W : Set (E n))) =
      ∫ x, q x * ψ x ∂sigma W) →
  ∀ y₀ : E (n - 1), ‖y₀‖ < r / (8 * (M + 1)) →
  let P := (W : Set (E n)) ∩ Metric.ball (a + Q.symm (WithLp.toLp 2 (y₀, b y₀))) ρ
  ∃ (v : E n → ℝ) (hv : ∀ x ∈ P, DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v P ∧ v =ᵐ[volume.restrict P] (u.val.fst : E n → ℝ) ∧
    section2C1BetaNorm β P ⟨v, hv⟩ ≤
      ENNReal.ofReal C *
        (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (E n)) ∩ Metric.ball a r)) + N)

end PaperFormalization.Internal

end
