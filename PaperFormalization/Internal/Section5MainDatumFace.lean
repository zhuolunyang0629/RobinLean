module

public import PaperFormalization.Internal.Section5MainDatumSide
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Topology.Algebra.Group.Basic

/-! # DATUM: one-sidedness at every point of a face of a `C¹`-chart boundary (Theorems 1.1 / 1.5)

`section5_main_datum_side` is applied at each face point `b = Qᵀ(τ, k τ)` of an open set `B` with `C¹` graph
charts at its frontier points, after translating `B` by `-b` (so that the chart sits at `0`). The outer side is
given by points `face(t) - (sσ) e ∉ B` for `0 < s < ε`. -/

set_option autoImplicit false

public section

open Filter Set
open scoped Topology ENNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- A pointwise bound from a bound on the extended sup norm. -/
theorem section5_main_datum_norm_le_of_supNorm {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {L : ℝ} (hL : 0 ≤ L)
    (h : Section3.section3SupNorm S f ≤ ENNReal.ofReal L) : ∀ x ∈ S, ‖f x‖ ≤ L := by
  intro x hx
  have h1 : ENNReal.ofReal ‖f x‖ ≤ Section3.section3SupNorm S f :=
    le_iSup (fun x : S => ENNReal.ofReal ‖f x‖) ⟨x, hx⟩
  exact (ENNReal.ofReal_le_ofReal_iff hL).1 (h1.trans h)

/-- One-sidedness along a face of `B`: near every face point, the face shifted by a small `(sσ) e`, `s > 0`,
lies in `B`. -/
theorem section5_main_datum_side_face {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    (hchart : ∀ x ∈ frontier B, ∃ r : ℝ, 0 < r ∧
      ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ B ↔ f y < z))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R₀ : ℝ} {k : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hkd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, DifferentiableAt ℝ k t)
    (hfr : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      Q.symm (WithLp.toLp 2 (t, k t)) ∈ frontier B)
    {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    (hout : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, ∀ s : ℝ, 0 < s → s < ε →
      Q.symm (WithLp.toLp 2 (t, k t)) -
        (s * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) ∉ B) :
    ∀ τ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n - 1)) in 𝓝 (0, τ), 0 < z.1 →
        Q.symm (WithLp.toLp 2 (z.2, k z.2)) +
          (z.1 * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) ∈ B := by
  intro τ hτ
  have hch := hchart _ (hfr τ hτ)
  obtain ⟨r, hr, Qx, f, hfC, hiff⟩ := hch
  set b : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 (τ, k τ)) with hb
  set D' : Set (EuclideanSpace ℝ (Fin n)) := (Homeomorph.addLeft b) ⁻¹' B with hD'
  have hmemD' : ∀ x, x ∈ D' ↔ b + x ∈ B := fun x => Iff.rfl
  have hD'o : IsOpen D' := hB.preimage (Homeomorph.addLeft b).continuous
  have hchart' : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
      ((0 : EuclideanSpace ℝ (Fin n)) + Qx.symm (WithLp.toLp 2 (y, z)) ∈ D' ↔ f y < z) := by
    intro y z hy hz
    rw [hmemD', zero_add]
    exact hiff y z hy hz
  have hfr' : ∀ᶠ τ' in 𝓝 τ, -b + Q.symm (WithLp.toLp 2 (τ', k τ')) ∈ frontier D' := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with τ' hτ'
    rw [hD', ← Homeomorph.preimage_frontier]
    change b + (-b + Q.symm (WithLp.toLp 2 (τ', k τ'))) ∈ frontier B
    rw [add_neg_cancel_left]
    exact hfr τ' hτ'
  have hout' : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      -((s * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ∉ D' := by
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    rw [hmemD', ← sub_eq_add_neg]
    exact hout τ hτ s hs.1 hs.2
  have hres := section5_main_datum_side hD'o hr Qx hfC hchart' Q (-b) (hkd τ hτ).hasFDerivAt
    (neg_add_cancel b) hfr' hσ hout'
  filter_upwards [hres] with z hz hz0
  have h := (hmemD' _).1 (hz hz0)
  have heq : b + (-b + Q.symm (WithLp.toLp 2 (z.2, k z.2)) +
      (z.1 * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) =
      Q.symm (WithLp.toLp 2 (z.2, k z.2)) +
        (z.1 * σ) • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by abel
  rwa [heq] at h

end PaperFormalization.Internal

end
