module

public import PaperFormalization.Internal.Section8StatementsHelpers
public import PaperFormalization.Internal.Section3Dong27Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Section 8 statements: local layer (Sections 3–4 for the variable local problem)

`s8_datum_transfer_statement`, `s8_reduced_equation_statement`, `s8_affine_bridge_statement`, `s8_local_estimates_statement`,
`s8_neumann_form_statement`, `s8_first_estimate_statement`, `s8_mean_control_statement`, `s8_centre_gradient_statement`,
`s8_grad_start_statement`, `s8_vertical_bound_statement` and the local `_of_nodes` forms.

Namespace `PaperFormalization.Internal.A52` (opened by the modules that prove these statements). Proof-free. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal.A52

/-! ## Local layer (Sections 3–4 for the variable local problem) -/

/-- Datum trick: a variable local solution is a constant-`γ` local solution with the solution-dependent datum `T u + (γ/Γᵢ)(gᵢ − T u)` (exact identity; lets the proved Lemma 4.1 act on variable solutions). Input-free. -/
def s8_datum_transfer_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R γ : ℝ), 0 < γ →
  ∀ (Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  (∀ i, ContinuousOn (h i) (Metric.ball 0 R)) →
  s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ h
    (fun i t => s8FaceTrace n hn W hb hl a Q ε h u i t +
      γ / Γ i t * (g i t - s8FaceTrace n hn W hb hl a Q ε h u i t)) u

/-- Variable reduced equation (variable Lemma 4.1, with `γ → γᵢ(y′)`, re-centred at `γ̄`, extra term): frozen `Section4.dimensional_reduction` through `s8_datum_transfer_statement`, plus per-face trace oscillation. Input-free. -/
def s8_reduced_equation_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ : ℝ) (_hγ₀ : 0 < γ₀)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∃ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
  let γbar : ℝ := 2 / ((Γ 0 0)⁻¹ + (Γ 1 0)⁻¹)
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  ∃ Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)), (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} ∧
  ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
  MemLp V 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
  MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y V DV ∧
  ∃ B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))), (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) = Metric.ball 0 R ∧
  ∃ (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))),
  MemLp b 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp Db 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧ Sobolev.has_weak_gradient_on B b Db ∧
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => V (Q.symm (WithLp.toLp 2 (t, z)))
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let c : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z =>
    (-2 * ε) • gradient (h 1).val t -
      (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let T := Section2.boundary_trace n hn W hb hl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  MemLp F 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume ∧
  (∀ᵐ t ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))),
    IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) ∧
    b t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
    Db t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
    F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t ∧
    G₁ t = (Γ 0 t)⁻¹ * s 0 t * (tr 0 t - b t) + (Γ 1 t)⁻¹ * s 1 t * (tr 1 t - b t) +
      ((Γ 0 t)⁻¹ * (s 0 t - 1) + (Γ 1 t)⁻¹ * (s 1 t - 1)) * b t ∧
    G₂ t = -(Γ 0 t)⁻¹ * s 0 t * g 0 t - (Γ 1 t)⁻¹ * s 1 t * g 1 t ∧
    ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
       ENNReal.ofReal |e t| * ENNReal.ofReal ‖Db t‖) ∧
    ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
       ENNReal.ofReal (‖t‖ ^ 2 * |b t|))) ∧
  (∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    Integrable (fun t => (2 * γbar⁻¹ * b t + G₁ t + G₂ t +
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) +
    (∫ t, (2 * γbar⁻¹ * b t + G₁ t + G₂ t +
      ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) * ψ t
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) = 0)

/-- Affine subtraction for the variable local problem (pattern `section5_affine_local_bridge`, `γ → Γᵢ(t)` in the Robin shift). Input-free. -/
def s8_affine_bridge_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε R c₁ c₂ γ₀ Λ : ℝ),
    0 < ε → 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∀ (h : Fin 2 → Section4.section4C2Graph (n - 1) R),
    Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val) →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u →
  ∀ (A bₙ : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))),
  ∃ (w : ↥(Sobolev.h1_subspace W))
    (gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      w.val.fst x = u.val.fst x -
        (A + inner ℝ b (Q (x - a)).fst + bₙ * (Q (x - a)).snd)) ∧
    (∀ i : Fin 2, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gNew i t = g i t - A - inner ℝ b t -
        bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        Γ i t * ((if i = 0 then -inner ℝ b (gradient (h i).val t) + bₙ
          else inner ℝ b (gradient (h i).val t) - bₙ) /
          Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) ∧
    s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) gNew w

/-- Variable Theorem 3.1 (via the laminate route; `γ⁻¹ → Γᵢ⁻¹` in the Neumann-form coefficients; first-estimate centre = Robin-weighted value at `0`). Input: Dong 2.7. -/
def s8_local_estimates_statement : Prop :=
  section3_dong27_laminate_statement →
    ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0)
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (γ₀ Λ R c₁ c₂ : ℝ)
    (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂),
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
          ∀ (a : EuclideanSpace ℝ (Fin n))
            (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
              WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
            (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
            section3_graph_geometry R c₁ c₂ h →
            ∃ W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
              (W : Set (EuclideanSpace ℝ (Fin n))) =
                section3GapSet Set.univ a Q ε R h 0 R ∧
              ∃ hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))),
                ∃ hl : Geometry.has_lipschitz_boundary W,
                  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
                    (u : ↥(Sobolev.h1_subspace W)),
                    s8FaceBonding R γ₀ Λ Γ →
                    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
                    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
                    ∀ x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                      a Q ε R h 0 (R / 2),
                      let ξ := (Q (x₀ - a)).fst
                      let r := section3Scale ε ξ
                      ‖ξ‖ + 2 * r ≤ R →
                      let N := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                        a Q ε R h ξ r
                      let N₂ := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n)))
                        a Q ε R h ξ (2 * r)
                      let S := section3DatumPatch R ξ (4 * r)
                      let G := section3HolderSeminorm β S (g 0) +
                        section3HolderSeminorm β S (g 1)
                      let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
                      let eₙ := Q.symm
                        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
                      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
                        ContDiffOn ℝ 1 v N₂ ∧
                        v =ᵐ[volume.restrict N₂] u.val.fst ∧
                        let L := ENNReal.ofReal r * section3SupNorm N (fderiv ℝ v) +
                          ENNReal.ofReal (r ^ (1 + (β : ℝ))) *
                            section3HolderSeminorm β N (fderiv ℝ v)
                        L ≤ ENNReal.ofReal C₁ *
                          (section3AverageL2 N₂ (fun x => u.val.fst x -
                            ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) +
                            J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
                        L ≤ ENNReal.ofReal C₂ *
                          (section3AverageL2 N₂
                              (fun x => u.val.fst x - section3Mean N₂ u.val.fst) +
                            J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
                            ENNReal.ofReal r *
                              section3SupNorm N₂ (fun x => fderiv ℝ v x eₙ))

/-- Variable Neumann form (pattern `section3_neumann_form_statement`): drift/zeroth/flux/source with `Γ̂ᵢ(z) = Γᵢ(ξ + r z′)` per face; constants after `(γ₀, Λ)`. Input-free. -/
def s8_neumann_form_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ Λ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ ν K : ℝ, 0 < ν ∧ 0 < K ∧
  ∀ (ε : ℝ), 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    let D : ℝ≥0∞ := ∑ i : Fin 2,
      (section3SupNorm (Metric.ball 0 2) (fun z' => g i (ξ + r • z')) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g i (ξ + r • z')))
    ∃ (A : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (c f : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
        (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = P →
        Sobolev.has_weak_gradient_on Pₒ w Dw ∧
        MemLp w 2 (volume.restrict P) ∧ MemLp Dw 2 (volume.restrict P)) ∧
      ContinuousOn A P ∧ ContinuousOn B P ∧ ContinuousOn F P ∧
      AEStronglyMeasurable b (volume.restrict P) ∧
      AEStronglyMeasurable c (volume.restrict P) ∧
      AEStronglyMeasurable f (volume.restrict P) ∧
      (∀ z ∈ P, ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) ∧
      (∀ z ∈ P, ‖B z‖ ≤ K ∧ ‖b z‖ ≤ K ∧ |c z| ≤ K) ∧
      (∀ z ∈ P, ∀ y ∈ P, ‖A z - A y‖ ≤ K * ‖z - y‖ ∧ ‖B z - B y‖ ≤ K * ‖z - y‖) ∧
      (∀ z ∈ P, ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal K * D ∧
        ENNReal.ofReal |f z| ≤ ENNReal.ofReal K * D) ∧
      (∀ z ∈ P, ∀ y ∈ P, z ≠ y →
        ENNReal.ofReal (‖F z - F y‖ / dist z y ^ (β : ℝ)) ≤ ENNReal.ofReal K * D) ∧
      ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
        ∫ z in P, (fderiv ℝ ζ z) (A z (Dw z) + w z • B z - F z) =
          ∫ z in P, (inner ℝ (b z) (Dw z) + c z * w z - f z) * ζ z

/-- Variable first estimate, centre = Robin-weighted value `cΓ` (pattern `section3_first_estimate_statement`). Input: Dong 2.7. -/
def s8_first_estimate_statement : Prop :=
  section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ Λ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C₁ : ℝ, 0 < C₁ ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ∀ x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2),
    let ξ := (Q (x₀ - a)).fst
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let N := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ r
    let N₂ := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (2 * r)
    let S := section3DatumPatch R ξ (4 * r)
    let G := section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)
    let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v N₂ ∧
      v =ᵐ[volume.restrict N₂] u.val.fst ∧
      section3SupNorm N (fderiv ℝ v) < (∞ : ℝ≥0∞) ∧
      ENNReal.ofReal r * section3SupNorm N (fderiv ℝ v) +
          ENNReal.ofReal (r ^ (1 + (β : ℝ))) * section3HolderSeminorm β N (fderiv ℝ v) ≤
        ENNReal.ofReal C₁ *
          (section3AverageL2 N₂ (fun x => u.val.fst x - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)) +
            J + ENNReal.ofReal (r ^ (β : ℝ)) * G)

/-- Variable mean control `|mean − cΓ| ≤ C(1+Λ)(…)` (pattern `section3_mean_control_statement`). Input-free. -/
def s8_mean_control_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ Λ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    s8FaceBonding R γ₀ Λ Γ →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ∀ x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2),
    let ξ := (Q (x₀ - a)).fst
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let N := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ r
    let N₂ := section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ (2 * r)
    let S := section3DatumPatch R ξ (4 * r)
    let G := section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)
    let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
    let eₙ := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
    ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v N₂ → v =ᵐ[volume.restrict N₂] u.val.fst →
      section3SupNorm N (fderiv ℝ v) < (∞ : ℝ≥0∞) →
      ENNReal.ofReal |section3Mean N₂ u.val.fst - ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)| ≤
        ENNReal.ofReal (C * (1 + Λ)) *
          (section3AverageL2 N₂ (fun x => u.val.fst x - section3Mean N₂ u.val.fst) +
            J + ENNReal.ofReal (r ^ (β : ℝ)) * G +
            ENNReal.ofReal r * section3SupNorm N₂ (fun x => fderiv ℝ v x eₙ))

/-- The abstract centre-gradient property from the variable Theorem 3.1 (pattern `s3_centre_gradient_statement`). Input: Dong 2.7. -/
def s8_centre_gradient_statement : Prop :=
  section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0), 0 < θ → θ < 1 →
  ∀ (γ₀ Λ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2),
    ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2), |g i t - g i t'| ≤ K * ‖t - t'‖) →
  s8CentreGradient n a Q ε R h V K C₁ C₂

/-- Initial bound `|∇V| ≤ Kg·K·q^{-1/2}` from the variable Theorem 3.1 (pattern `section5_tg_grad_start`). Input: Dong 2.7. -/
def s8_grad_start_statement : Prop :=
  section3_dong27_laminate_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ₀ Λ R c₁ c₂ : ℝ) (θ : ℝ≥0),
    0 < R → 0 < γ₀ → 0 < c₁ → 0 < c₂ → 0 < θ → θ < 1 →
  ∃ Kg : ℝ, 1 ≤ Kg ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (R / 2),
    ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Bounded vertical derivative in the thin gap (pattern `vertical_derivative_bound_statement`; flux `Γᵢ⁻¹(gᵢ − V)` bounded by `2K/γ₀`). Inputs: Dong 2.7, GT 8.11. -/
def s8_vertical_bound_statement : Prop :=
  section3_dong27_laminate_statement → Internal.section5_a01_gt811_smooth_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0), 0 < θ → θ < 1 →
  ∀ (γ₀ Λ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε : ℝ), 0 < ε → ε < R / 4 → ε ≤ R ^ 2 / 16 →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  Section3.section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), 0 ≤ K →
  s8FaceBonding R γ₀ Λ Γ →
  s8LocalSol n hn W hb hl a Q ε R Γ h g u →
  ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) →
  V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
  (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K) →
  (∀ i, g i 0 = 0) →
  (∀ i, Section3.section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K) →
  ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R h 0 (3 * R / 8),
    |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ C * K

/-! ## `_of_nodes` forms -/

/-- `s8_first_estimate_statement` from `s8_neumann_form_statement` (with the proved slab regularity, local chart, patch geometry; affine data redone with `Γᵢ(0)`). -/
def s8_first_estimate_of_nodes_statement : Prop :=
  s8_neumann_form_statement → s8_first_estimate_statement

/-- `s8_local_estimates_statement` from `s8_first_estimate_statement` and `s8_mean_control_statement`. -/
def s8_local_estimates_of_nodes_statement : Prop :=
  s8_first_estimate_statement → s8_mean_control_statement → s8_local_estimates_statement

/-- `s8_centre_gradient_statement` from `s8_local_estimates_statement`. -/
def s8_centre_gradient_of_nodes_statement : Prop :=
  s8_local_estimates_statement → s8_centre_gradient_statement

/-- `s8_grad_start_statement` from `s8_local_estimates_statement`. -/
def s8_grad_start_of_nodes_statement : Prop :=
  s8_local_estimates_statement → s8_grad_start_statement

/-- `s8_vertical_bound_statement` from `s8_local_estimates_statement`. -/
def s8_vertical_bound_of_nodes_statement : Prop :=
  s8_local_estimates_statement → s8_vertical_bound_statement

end PaperFormalization.Internal.A52

end
