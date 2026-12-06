module

public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Internal.GT836FlatEstimateNorm
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # Outer Dirichlet final assembly: constants and `ℝ≥0∞` bookkeeping

`main_consts`: the chart scale `s = r/(4(M+1))` and its elementary relations.
`main_abs_le_c1beta`: `|F| ≤ ‖F‖_{C^{1,β}}`. `main_jet_T`: the
`gt_core` jet bound on `S* = B(0,1) ∩ {z_j ≥ 0}` controls `section2C1BetaNorm` on any `T ⊆ S*` up to the
factor `n + 1`. `main_arith`: the final constant bookkeeping. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- The chart scale `s = r/(4(M+1))`: positive, `4(M+1)s = r`, `3s ≤ r`, and `r/(8(M+1)) = s/2`. -/
theorem main_consts {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    0 < r / (4 * (M + 1)) ∧ 4 * (M + 1) * (r / (4 * (M + 1))) = r ∧
      r / (4 * (M + 1)) * 3 ≤ r ∧ r / (8 * (M + 1)) = r / (4 * (M + 1)) / 2 := by
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨by positivity, by field_simp, ?_, by field_simp; ring⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- `|F x| ≤ ‖F‖_{C^{1,β}(ℝⁿ)}` when the norm is finite. -/
theorem main_abs_le_c1beta {n : ℕ} (β : ℝ≥0) (F : E n → ℝ)
    (hd : ∀ x ∈ (Set.univ : Set (E n)), DifferentiableAt ℝ F x)
    (hNF : Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩ < ⊤) (x : E n) :
    |F x| ≤ (Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩).toReal := by
  have h1 : ENNReal.ofReal ‖F x‖ ≤ Section3.section3SupNorm Set.univ F :=
    le_iSup (fun y : (Set.univ : Set (E n)) => ENNReal.ofReal ‖F y‖) ⟨x, trivial⟩
  have h2 : Section3.section3SupNorm Set.univ F ≤
      Section2.section2C1BetaNorm β Set.univ ⟨F, hd⟩ :=
    le_add_right (le_add_right le_rfl)
  rw [← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_iff_le_toReal hNF.ne).1 (h1.trans h2)

/-- A sum over `Fin n` of terms bounded by `X` is at most `n X`. -/
theorem main_sum_le {n : ℕ} (g : Fin n → ℝ≥0∞) {X : ℝ≥0∞} (h : ∀ i, g i ≤ X) :
    ∑ i, g i ≤ (n : ℝ≥0∞) * X := by
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `A + n B + n C ≤ (n + 1)(A + B + C)` in `ℝ≥0∞`. -/
theorem main_three_le (n : ℕ) (A B C : ℝ≥0∞) :
    A + (n : ℝ≥0∞) * B + (n : ℝ≥0∞) * C ≤ ((n : ℝ≥0∞) + 1) * (A + B + C) := by
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (le_mul_of_one_le_left' le_add_self) ?_) ?_
  · exact mul_le_mul_left le_self_add B
  · exact mul_le_mul_left le_self_add C

/-- The `gt_core` jet bound on `S* = B(0,1) ∩ {z_j ≥ 0}` controls `section2C1BetaNorm` on `T ⊆ S*`. -/
theorem main_jet_T {n : ℕ} (β : ℝ≥0) (j : Fin n) (V : E n → ℝ) (DV : E n → E n)
    {T : Set (E n)} (hT : T ⊆ {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j})
    (hd : ∀ x ∈ T, DifferentiableAt ℝ V x)
    (hjet : Section2.section2C1BetaNorm β T ⟨V, hd⟩ ≤
      (⨆ x : T, ENNReal.ofReal |V x|) + ∑ i, (⨆ x : T, ENNReal.ofReal |DV x i|) +
        ∑ i, eHolderNorm β (fun x : T => DV x i)) :
    Section2.section2C1BetaNorm β T ⟨V, hd⟩ ≤ ((n : ℝ≥0∞) + 1) *
      ((⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j}, ENNReal.ofReal |V x|) +
          (⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j},
            ENNReal.ofReal |DV x i|) +
          (⨆ i : Fin n, eHolderNorm β
            (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => DV x i))) := by
  have hA := gt836_v10b_iSup_mono (fun x => ENNReal.ofReal |V x|) hT
  have hB := main_sum_le (fun i => ⨆ x : T, ENNReal.ofReal |DV x i|) (X :=
      ⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j}, ENNReal.ofReal |DV x i|)
    fun i => (gt836_v10b_iSup_mono (fun x => ENNReal.ofReal |DV x i|) hT).trans
      (le_iSup (fun i => ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j},
        ENNReal.ofReal |DV x i|) i)
  have hC := main_sum_le (fun i => eHolderNorm β (fun x : T => DV x i)) (X :=
      ⨆ i : Fin n, eHolderNorm β (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => DV x i))
    fun i => (gt836_v10b_eHolderNorm_mono β (fun x => DV x i) hT).trans
      (le_iSup (fun i => eHolderNorm β
        (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => DV x i)) i)
  exact hjet.trans ((add_le_add (add_le_add hA hB) hC).trans (main_three_le n _ _ _))

/-- Positivity of the final constant. -/
theorem main_Cfin_pos {n : ℕ} {c1 CG dC : ℝ} (hc1 : 0 ≤ c1) (hCG : 0 ≤ CG) (hdC : 0 ≤ dC) :
    0 < c1 * (n + 1) * CG * (1 + 1 + dC) + 1 + 1 := by
  positivity

/-- Final constant bookkeeping for the outer Dirichlet estimate. -/
theorem main_arith {n : ℕ} {A Bv NF J E1 X : ℝ≥0∞} {c1 CG dC NFr : ℝ} (hc1 : 0 ≤ c1)
    (hCG : 0 ≤ CG) (hdC : 0 ≤ dC) (hNFr : 0 ≤ NFr) (hNF : NF = ENNReal.ofReal NFr)
    (h1 : A ≤ Bv + NF) (h2 : Bv ≤ ENNReal.ofReal c1 * (((n : ℝ≥0∞) + 1) * J))
    (h4 : J ≤ ENNReal.ofReal CG * (E1 + ENNReal.ofReal (dC * NFr)))
    (h5 : E1 ≤ X + ENNReal.ofReal NFr) :
    A ≤ ENNReal.ofReal (c1 * (n + 1) * CG * (1 + 1 + dC) + 1 + 1) * (X + NF) := by
  subst hNF
  have key := gt836_v10b_final_arith X (r := c1 * (n + 1)) (CG := CG) (C₁ := 1) (c₂ := dC)
    (N := NFr) (by positivity) hCG zero_le_one hdC hNFr
  rw [one_mul] at key
  have hn1 : ENNReal.ofReal (c1 * (n + 1)) = ENNReal.ofReal c1 * ((n : ℝ≥0∞) + 1) := by
    rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h3 : J ≤ ENNReal.ofReal CG * ((X + ENNReal.ofReal NFr) + ENNReal.ofReal (dC * NFr)) :=
    h4.trans (by gcongr)
  calc A ≤ Bv + ENNReal.ofReal NFr := h1
    _ ≤ ENNReal.ofReal c1 * (((n : ℝ≥0∞) + 1) * (ENNReal.ofReal CG *
          ((X + ENNReal.ofReal NFr) + ENNReal.ofReal (dC * NFr)))) + ENNReal.ofReal NFr := by
        gcongr
        exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (c1 * (n + 1)) * (ENNReal.ofReal CG *
          ((X + ENNReal.ofReal NFr) + ENNReal.ofReal (dC * NFr))) + ENNReal.ofReal NFr := by
        rw [hn1, mul_assoc]
    _ ≤ _ := key

end PaperFormalization.Internal.GT836V11

end
