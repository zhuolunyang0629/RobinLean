module

public import PaperFormalization.Internal.Section5QuadraticRemainderJet
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Uniform quadratic remainder (Section 5, N02)

`section5_quadratic_remainder_uniform`: the constant in the quadratic-gap remainder bounds depends
only on the C²,σ norms: `g = h₀ - h₁ - μ|t|²` has `g(0) = 0`, `∇g(0) = 0`, `D²g(0) = 0` by the
decay hypothesis, and `D²g` is Hölder with constant at most `M₀ + M₁`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5
open scoped NNReal ENNReal ContDiff Topology

/-- The real inner product as a bundled continuous bilinear map. -/
@[expose] noncomputable def section5_qr_innerCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) where
  toFun v := innerSL ℝ v
  map_add' v w := map_add _ v w
  map_smul' c v := by simp
  cont := (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous

local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

theorem section5_qr_innerCLM_apply (d : ℕ) (v w : EuclideanSpace ℝ (Fin d)) :
    section5_qr_innerCLM d v w = inner ℝ v w := rfl

theorem section5_qr_gradient_norm {d : ℕ} (f₀ f₁ : E d → ℝ) (μ : ℝ) (t : E d) :
    ‖gradient f₀ t - gradient f₁ t - (2 * μ) • t‖ =
      ‖fderiv ℝ f₀ t - fderiv ℝ f₁ t - ((2 * μ) • section5_qr_innerCLM d) t‖ := by
  rw [← (InnerProductSpace.toDual ℝ (E d)).norm_map]
  congr 1
  rw [map_sub, map_sub, map_smulₛₗ, toDual_gradient, toDual_gradient]
  ext w
  simp [section5_qr_innerCLM_apply, InnerProductSpace.toDual_apply_apply]

theorem section5_qr_hasFDerivAt_quad {d : ℕ} (μ : ℝ) (x : E d) :
    HasFDerivAt (fun y : E d => μ * ‖y‖ ^ 2)
      (((2 * μ) • section5_qr_innerCLM d) x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul μ).congr_fderiv ?_
  ext w
  simp [section5_qr_innerCLM_apply]
  ring

theorem section5_qr_hessian_holder {d : ℕ} {R : ℝ} {σ : ℝ≥0}
    (g : Section4.section4C2Graph d R) {M : ℝ} (hM : 0 ≤ M)
    (hn : Section4.section4C2HolderNorm σ g = ENNReal.ofReal M) (x y : E d)
    (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ‖fderiv ℝ (fderiv ℝ g.val) x - fderiv ℝ (fderiv ℝ g.val) y‖ ≤
      M * ‖x - y‖ ^ (σ : ℝ) := by
  have h1 := (section4C2HolderNorm_fourth_le σ g).trans hn.le
  have h2 := (section3HolderSeminorm_le_iff_holderWith σ (Metric.ball 0 R)
    (fderiv ℝ (fderiv ℝ g.val)) M hM).1 h1
  have h3 := h2.dist_le ⟨x, mem_ball_zero_iff.2 hx⟩ ⟨y, mem_ball_zero_iff.2 hy⟩
  simp only [Subtype.dist_eq, dist_eq_norm] at h3
  exact h3

theorem section5_quadratic_remainder_uniform : ∀ (d : ℕ) (R μ : ℝ)
    (hR : 0 < R) (hμ : 0 < μ) (σ : ℝ≥0) (hσ : 0 < σ) (hσ1 : σ < 1)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∃ A : ℝ, 0 < A ∧ ∀ (h : Fin 2 → Section4.section4C2Graph d R),
    (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
    section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
    ∀ t ∈ Metric.ball (0 : E d) R,
      |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ A * ‖t‖ ^ (2 + (σ : ℝ)) ∧
      ‖gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t‖ ≤
        A * ‖t‖ ^ (1 + (σ : ℝ)) := by
  intro d R μ hR hμ σ hσ hσ1 M hM
  refine ⟨M 0 + M 1 + 1, by linarith [hM 0, hM 1], ?_⟩
  intro h hnorm hgap t ht
  obtain ⟨Ah, -, hb⟩ := hgap
  have hσr : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hK0 : 0 ≤ M 0 + M 1 := by linarith [hM 0, hM 1]
  have hC2 : ∀ (i : Fin 2) (x : E d), ‖x‖ < R → ContDiffAt ℝ 2 (h i).val x :=
    fun i x hx => (h i).property.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))
  have hD1 : ∀ (i : Fin 2) (x : E d), ‖x‖ < R →
      HasFDerivAt (h i).val (fderiv ℝ (h i).val x) x :=
    fun i x hx => ((hC2 i x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : ∀ (i : Fin 2) (x : E d), ‖x‖ < R →
      HasFDerivAt (fderiv ℝ (h i).val) (fderiv ℝ (fderiv ℝ (h i).val) x) x :=
    fun i x hx => (((hC2 i x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  let L : E d →L[ℝ] (E d →L[ℝ] ℝ) := (2 * μ) • section5_qr_innerCLM d
  let Φ : E d → (E d →L[ℝ] ℝ) :=
    fun y => fderiv ℝ (h 0).val y - fderiv ℝ (h 1).val y - L y
  let Φ' : E d → (E d →L[ℝ] (E d →L[ℝ] ℝ)) := fun y =>
    fderiv ℝ (fderiv ℝ (h 0).val) y - fderiv ℝ (fderiv ℝ (h 1).val) y - L
  have hΦ : ∀ x : E d, ‖x‖ < R → HasFDerivAt Φ (Φ' x) x :=
    fun x hx => ((hD2 0 x hx).sub (hD2 1 x hx)).sub L.hasFDerivAt
  have hK : ∀ x : E d, ‖x‖ < R → ‖Φ' x - Φ' 0‖ ≤ (M 0 + M 1) * ‖x‖ ^ (σ : ℝ) := by
    intro x hx
    have h0 : ‖(0 : E d)‖ < R := by simpa using hR
    have e : Φ' x - Φ' 0 =
        (fderiv ℝ (fderiv ℝ (h 0).val) x - fderiv ℝ (fderiv ℝ (h 0).val) 0) -
        (fderiv ℝ (fderiv ℝ (h 1).val) x - fderiv ℝ (fderiv ℝ (h 1).val) 0) := by
      simp only [Φ']; abel
    have hn := norm_sub_le
      (fderiv ℝ (fderiv ℝ (h 0).val) x - fderiv ℝ (fderiv ℝ (h 0).val) 0)
      (fderiv ℝ (fderiv ℝ (h 1).val) x - fderiv ℝ (fderiv ℝ (h 1).val) 0)
    rw [e]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (h 0).val) x - fderiv ℝ (fderiv ℝ (h 0).val) 0‖ +
          ‖fderiv ℝ (fderiv ℝ (h 1).val) x - fderiv ℝ (fderiv ℝ (h 1).val) 0‖ := hn
      _ ≤ M 0 * ‖x - 0‖ ^ (σ : ℝ) + M 1 * ‖x - 0‖ ^ (σ : ℝ) :=
          add_le_add (section5_qr_hessian_holder (h 0) (hM 0) (hnorm 0) x 0 hx h0)
            (section5_qr_hessian_holder (h 1) (hM 1) (hnorm 1) x 0 hx h0)
      _ = (M 0 + M 1) * ‖x‖ ^ (σ : ℝ) := by rw [sub_zero]; ring
  have hA : ∀ x : E d, ‖x‖ < R → ‖Φ x‖ ≤ Ah * ‖x‖ ^ (1 + (σ : ℝ)) := by
    intro x hx
    have := (hb x (mem_ball_zero_iff.2 hx)).2
    rwa [section5_qr_gradient_norm] at this
  obtain ⟨hΦ0, hΦt⟩ := section5_qr_jet_decay hR hσr hK0 hΦ hK hA
  let g : E d → ℝ := fun y => (h 0).val y - (h 1).val y - μ * ‖y‖ ^ 2
  have hg : ∀ x : E d, ‖x‖ < R → HasFDerivAt g (Φ x) x := fun x hx =>
    (((hD1 0 x hx).sub (hD1 1 x hx)).sub (section5_qr_hasFDerivAt_quad μ x))
  have hg0 : g 0 = 0 :=
    section5_qr_zero_of_decay hR (hg 0 (by simpa using hR)).continuousAt
      (A := Ah) (p := 2 + (σ : ℝ)) (by linarith) (fun x hx => by
        simpa [Real.norm_eq_abs, g] using (hb x (mem_ball_zero_iff.2 hx)).1)
  have htR : ‖t‖ < R := mem_ball_zero_iff.1 ht
  have hnn : 0 ≤ ‖t‖ ^ (2 + (σ : ℝ)) := Real.rpow_nonneg (norm_nonneg t) _
  have hnn1 : 0 ≤ ‖t‖ ^ (1 + (σ : ℝ)) := Real.rpow_nonneg (norm_nonneg t) _
  constructor
  · have hmv := section5_qr_mean_value (f := g) (f' := Φ) (φ := 0)
      (C := (M 0 + M 1) * ‖t‖ ^ (1 + (σ : ℝ))) htR hg (fun x hx => by
        rw [sub_zero]
        exact (hΦt x (lt_of_le_of_lt hx htR)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)) hK0))
    have hpow : ‖t‖ ^ (1 + (σ : ℝ)) * ‖t‖ = ‖t‖ ^ (2 + (σ : ℝ)) := by
      rw [← Real.rpow_add_one' (norm_nonneg t) (by linarith)]; ring_nf
    rw [hg0] at hmv
    have hmv' : |g t| ≤ (M 0 + M 1) * ‖t‖ ^ (2 + (σ : ℝ)) := by
      simpa [Real.norm_eq_abs, mul_assoc, hpow] using hmv
    calc _ ≤ (M 0 + M 1) * ‖t‖ ^ (2 + (σ : ℝ)) := hmv'
      _ ≤ (M 0 + M 1 + 1) * ‖t‖ ^ (2 + (σ : ℝ)) := by nlinarith
  · rw [section5_qr_gradient_norm] at *
    have := hΦt t htR
    calc _ ≤ (M 0 + M 1) * ‖t‖ ^ (1 + (σ : ℝ)) := this
      _ ≤ (M 0 + M 1 + 1) * ‖t‖ ^ (1 + (σ : ℝ)) := by nlinarith

end PaperFormalization.Internal

end
