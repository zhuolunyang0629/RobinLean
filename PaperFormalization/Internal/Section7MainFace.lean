module

public import PaperFormalization.Internal.Section7MainFaceOne

/-! # Theorem 1.2 (Section 7): the face estimate (Section7MainFace)

the face estimate (`t7_face_datum_of_sign_statement`) of Theorem 1.2: from the pointwise sign bound, the face datum
`gᵢ = vM ∘ faceᵢ` satisfies `gᵢ(0) = 0`, `∂₁gᵢ(0) ≥ 1/(1+kᵢγ)`, `|Dgᵢ(0)| ≤ K` and
`|gᵢ(t) − gᵢ(0) − Dgᵢ(0)t| ≤ K|t|^{1+β}` on `|t| < 1/2`, with `K = 10 L`: the face is approximated by its inward
shifts by `δ eₙ` (in the convex `Dᵢ`, where `DvM` is `β`-Hölder with constant `L`), and `δ → 0` uses the
continuity of `vM` on `closure Dᵢ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- Derivative and Taylor bounds for one face datum. -/
theorem section7_face_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} {i : Fin 2}
    {vM : EuclideanSpace ℝ (Fin n) → ℝ} {β L : ℝ} (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hcont : ContinuousOn vM (closure (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))))
    (hdiff : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ vM x)
    (hsup : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ vM x‖ ≤ L)
    (hhol : ∀ x ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))),
        ‖fderiv ℝ vM x - fderiv ℝ vM y‖ ≤ L * ‖x - y‖ ^ β)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2),
      g t = vM (t7Lift n t (section7FaceZ ε i ‖t‖)))
    (hgd : DifferentiableAt ℝ g 0) :
    ‖fderiv ℝ g 0‖ ≤ L + 5 * L ∧
      ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ < 1 / 2 →
        |g t - g 0 - fderiv ℝ g 0 t| ≤ 2 * (5 * L) * ‖t‖ ^ (1 + β) := by
  refine section7_face_limit hgd
    (G := fun δ t => vM (t7Lift n t (section7FaceZ ε i ‖t‖ + section7FaceS i δ)))
    (A := fun δ x => fderiv ℝ vM (t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ +
      section7FaceS i δ)) (t7Lift n x 0))
    (K := 5 * L) (M := L) (δ₀ := 1 / 2) (e := 1 + β) (by positivity) hL (by linarith) (by norm_num)
    ?_ ?_ ?_ ?_
  · intro δ τ x
    have e : t7Lift n (τ • x) 0 = τ • t7Lift n x 0 := by rw [section7_lift_smul, mul_zero]
    simp only [e, map_smul, smul_eq_mul]
  · intro δ hδ hδ1 x
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ < 1 / 2 := by rw [norm_zero]; norm_num
    have hp := section7_face_shift_mem hn ε i hδ hδ1 h0
    have h1 := (fderiv ℝ vM (t7Lift n 0 (section7FaceZ ε i ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ +
      section7FaceS i δ))).le_opNorm (t7Lift n x 0)
    rw [Real.norm_eq_abs, section7_lift_norm hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hsup _ hp) (norm_nonneg _))
  · intro δ hδ hδ1 x hx
    exact section7_face_shift_taylor hn hL hβ0 hβ1 hdiff hsup hhol hδ hδ1 hx
  · intro x hx η hη
    rw [hg x (mem_ball_zero_iff.2 hx)]
    exact section7_face_shift_tendsto hn hcont hx hη

/-- **The face estimate** (`t7_face_datum_of_sign_statement`), with `K = 10 L`. -/
theorem section7_t7_face_datum_of_sign : t7_face_datum_of_sign_statement := by
  intro hSIGN hL7 n hn γ hγ k β L hβ hβ1 hL
  refine ⟨10 * L, by positivity, ?_⟩
  intro ε u hε hsol vM hcont hae hC1 hnorm g hg
  have hsign := (hSIGN hL7 n hn γ hγ k ε u (by linarith) hsol).2 vM hcont hae
  have hdat := fun i => section7_face_data (t7D n hn ε i).isOpen hL (hC1 i) (hnorm i)
  have hg0 : ∀ i, g i 0 = 0 := fun i => section7_face_g_zero hn (hsign i) (hg i)
  have hone := fun i (hd : DifferentiableAt ℝ (g i) 0) =>
    section7_face_one hn hL β.coe_nonneg hβ1 (hcont i) (hdat i).1 (hdat i).2.1 (hdat i).2.2 (hg i) hd
  refine ⟨hg0, fun i hd => ?_, fun i hd => ?_, fun i hd t ht => ?_⟩
  · exact section7_face_deriv_lower hn (fun x hx h => (hsign i x hx).1 h) (hg i) (hg0 i) hd
  · have := (hone i hd).1
    linarith
  · have := (hone i hd).2 t (mem_ball_zero_iff.1 ht)
    linarith

end PaperFormalization.Internal

end
