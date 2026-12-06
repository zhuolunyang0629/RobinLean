module

public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainSignAux

/-! # Theorem 1.2 (Section 7): pointwise linear bounds (Section7MainSign)

the pointwise sign bound (`t7_pointwise_linear_statement`) of Theorem 1.2: Lemma 7.3's a.e. bounds are pointwise for continuous representatives. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology

namespace PaperFormalization.Internal

theorem section7_t7_pointwise_linear : t7_pointwise_linear_statement := by
  intro hL7 n hn γ hγ k ε u hε4 hsol
  obtain ⟨hγ0, hk, hε, hΩb, hΩl, hDl, hDi, hcl, hgap, φ, hφ, hrob⟩ := hsol
  obtain ⟨hA, hB, hC, hD⟩ :=
    hL7 n hn γ hγ0 hγ k hk ε hε hε4 hΩb hΩl hDl hDi hcl hgap φ hφ u hrob
  have hUo : IsOpen (t7U n hn ε) := (t7Ω n).isOpen.sdiff isClosed_closure
  have hFw : ∀ (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      σ * (y + s • (σ • EuclideanSpace.single (t7i1 n hn) (1 : ℝ))) (t7i1 n hn) =
        σ * y (t7i1 n hn) + s * (σ * σ) := by
    intro σ y s; simp; ring
  refine ⟨?_, ?_⟩
  · intro v hv hae x hx
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y (t7i1 n hn)) := by fun_prop
    constructor
    · intro h0
      refine section7_sign_closure_le (F := fun y => y (t7i1 n hn)) hUo subset_rfl hcont hcont hv
        ?_ hx ?_
      · filter_upwards [hA, hae] with y h1 h2 h3
        rw [h2]; exact h1 h3.le
      · refine section7_sign_mem_closure_open hUo (w := EuclideanSpace.single (t7i1 n hn) (1 : ℝ))
          ?_ hx h0
        intro y s; simp
    · intro h0
      have := section7_sign_closure_le (F := fun y => -y (t7i1 n hn))
        (f := fun y => -v y) (g := fun y => -y (t7i1 n hn)) hUo subset_rfl hcont.neg hcont.neg
        hv.neg ?_ hx ?_
      · simpa using this
      · filter_upwards [hC, hae] with y h1 h2 h3
        rw [h2]; have := h1 (by linarith); linarith
      · refine section7_sign_mem_closure_open hUo
          (w := (-1 : ℝ) • EuclideanSpace.single (t7i1 n hn) (1 : ℝ)) ?_ hx (by simpa using h0)
        intro y s; simpa using hFw (-1) y s
  · intro vM hvM hae i x hx
    have haei : vM =ᵐ[volume.restrict (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n)))]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (by fin_cases i <;> simp) hae
    have hDo : IsOpen (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) := (t7D n hn ε i).isOpen
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y (t7i1 n hn)) := by fun_prop
    have hi1 : (t7i1 n hn) ≠ (t7iN n hn) := by
      simp only [ne_eq, Fin.ext_iff]; omega
    set c : EuclideanSpace ℝ (Fin n) :=
      (if i = 0 then 1 + ε / 2 else -(1 + ε / 2)) • t7eN n hn with hcdef
    have hDeq : (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball c 1 := rfl
    have hc : c (t7i1 n hn) = 0 := by
      have hE : t7eN n hn (t7i1 n hn) = 0 := by simp [t7eN, hi1]
      rw [hcdef, PiLp.smul_apply, hE, smul_zero]
    have hκ : 0 < 1 + k i * γ := by have := hk i; positivity
    have hx' : x ∈ closure (Metric.ball c 1) := hDeq ▸ hx
    constructor
    · intro h0
      refine section7_sign_closure_le (F := fun y => y (t7i1 n hn))
        (g := fun y => y (t7i1 n hn) / (1 + k i * γ)) hDo subset_closure hcont
        (hcont.div_const _) (hvM i) ?_ hx ?_
      · filter_upwards [hB i, haei] with y h1 h2 h3
        rw [h2]; exact h1 h3.le
      · have h := section7_sign_mem_closure_ball 1 (Or.inl rfl) (t7i1 n hn) hc hx'
          (by simpa using h0)
        simp only [one_mul] at h
        rwa [hDeq]
    · intro h0
      have := section7_sign_closure_le (F := fun y => -y (t7i1 n hn))
        (f := fun y => -vM y) (g := fun y => -(y (t7i1 n hn) / (1 + k i * γ))) hDo subset_closure
        hcont.neg (hcont.div_const _).neg (hvM i).neg ?_ hx ?_
      · exact neg_le_neg_iff.1 this
      · filter_upwards [hD i, haei] with y h1 h2 h3
        rw [h2]; have := h1 (by linarith); linarith
      · have h := section7_sign_mem_closure_ball (-1) (Or.inr rfl) (t7i1 n hn) hc hx'
          (by simpa using h0)
        simp only [neg_mul, one_mul] at h
        rwa [hDeq]

end PaperFormalization.Internal

end
