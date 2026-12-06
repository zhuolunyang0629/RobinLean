module

public import PaperFormalization.Internal.GT836FlatEstimateSign
public import PaperFormalization.Internal.GT836FlatEstimateNorm

/-! # Flat estimate helpers: the reflected coefficients and divergence datum (continuity and GT `C^β` bounds on `B(0,2ρ)`) -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- The reflected coefficient entry `σᵢσₖ Aᵢₖ ∘ fold`: continuous on the closed ball and `C^β`
bounded by `2K` on the open ball `B(0,2ρ)`. -/
theorem gt836_v10b_reflected_coeff {n : ℕ} (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    {K ρ s : ℝ} (hρ : 0 < ρ) (hρs : 2 * ρ < s) (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hAK : ∀ i k : Fin n, (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ENNReal.ofReal |A i k x|) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => A i k x) ≤
        ENNReal.ofReal K)
    (hAjet : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 →
      ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) (i k : Fin n) :
    ContinuousOn (fun x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
      (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
        A i k (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) ∧
    (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ENNReal.ofReal
        |(if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x.1 j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          A i k (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) =>
        (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x.1 j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          A i k (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (2 * K) := by
  have hS : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) | 0 ≤ y j} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s :=
    fun y hy => Metric.closedBall_subset_ball hρs hy.1
  have h2K : (2 : ℝ≥0∞) * ENNReal.ofReal K = ENNReal.ofReal (2 * K) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hAe := (gt836_v10b_reflected_entry_le j i k β hβ0 hβ1 (by positivity : (0 : ℝ) < 2 * ρ)
      (A i k) (fun hik x hx hxj => by
        have hxs : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s :=
          Metric.closedBall_subset_ball hρs hx
        by_cases hi : i = j
        · have hk : k ≠ j := fun hk => hik ⟨fun _ => hk, fun _ => hi⟩
          rw [hi]
          exact (hAjet x hxs hxj k hk).2
        · have hk : k = j := by
            by_contra hk
            exact hik ⟨fun h => absurd h hi, fun h => absurd h hk⟩
          rw [hk]
          exact (hAjet x hxs hxj i hi).1)).trans
      ((gt836_v10b_mul_le_mul_left ((gt836_v10b_c0_mono β hS (A i k)).trans (hAK i k)) 2).trans
        (le_of_eq h2K))
  refine ⟨ContinuousOn.mono (gt836_v10b_continuousOn_of_eHolderNorm β hβ0
    (fun x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
      A i k (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hAe)))
      Metric.closure_ball_subset_closedBall, ?_⟩
  exact (gt836_v10b_c0_mono β Metric.ball_subset_closedBall
    (fun x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
      A i k (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))).trans hAe

/-- The reflected divergence datum `σᵢ Fᵢ ∘ fold`: continuous on the closed ball and with GT data norm
at most `n · 2 MF` on the open ball `B(0,2ρ)`. -/
theorem gt836_v10b_reflected_datum {n : ℕ} (j : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    {ρ MF : ℝ} (hρ : 0 < ρ) (hMF : 0 ≤ MF) (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hFj : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), y j = 0 → F j y = 0)
    (hFb : ∀ i : Fin n,
      (⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) | 0 ≤ y j},
          ENNReal.ofReal |F i x|) +
        eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) |
          0 ≤ y j} => F i x) ≤ ENNReal.ofReal MF) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 (fun i =>
        (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          F i (if 0 ≤ x j then x else
            (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n)))
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ))) ∧
    (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ), ENNReal.ofReal
        ‖(WithLp.toLp 2 (fun i => (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          F i (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n))‖) +
      eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) =>
        (WithLp.toLp 2 (fun i => (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          F i (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n))) ≤
      ENNReal.ofReal (n * (2 * MF)) := by
  have hFe := fun (i : Fin n) =>
    (gt836_v10b_reflected_single_le j i β hβ0 hβ1 (by positivity : (0 : ℝ) < 2 * ρ) (F i)
      (fun hij x hx hxj => by rw [hij]; exact hFj x hx hxj)).trans
      (gt836_v10b_mul_le_mul_left (hFb i) 2)
  refine ⟨(PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
    ContinuousOn.mono (gt836_v10b_continuousOn_of_eHolderNorm β hβ0
      (fun x => (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * F i (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
        (le_add_self.trans (hFe i)))) Metric.closure_ball_subset_closedBall), ?_⟩
  have hdata := (gt836_v10b_vec_holder_le β (fun i (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n))
      (2 * ρ)) => (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) *
        F i (if 0 ≤ x.1 j then x.1 else
          (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n))))).trans
    (Finset.sum_le_sum fun i _ => (gt836_v10b_c0_mono β Metric.ball_subset_closedBall (fun x =>
      (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * F i (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))))).trans
          (hFe i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdata
  refine hdata.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

end PaperFormalization.Internal

end
