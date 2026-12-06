module

public import PaperFormalization.Internal.GT836FlatEstimateFold

/-! # Flat estimate helpers: sign-reflected coefficients (parity, `C^β` bounds, ellipticity) -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Even parity: the sign product is `1` when `i` and `k` are both or neither the normal index. -/
theorem gt836_v10b_sign_even {n : ℕ} (j i k : Fin n) (hik : (i = j ↔ k = j)) (t c : ℝ) :
    (if t < 0 ∧ i = j then (-1 : ℝ) else 1) * (if t < 0 ∧ k = j then (-1 : ℝ) else 1) * c = c := by
  by_cases hi : i = j
  · have hk := hik.1 hi
    by_cases ht : t < 0
    · simp [hi, hk, ht]
    · simp [hi, hk, ht]
  · have hk : ¬ k = j := fun h => hi (hik.2 h)
    simp [hi, hk]

/-- Odd parity: exactly one of `i`, `k` is the normal index. -/
theorem gt836_v10b_sign_odd {n : ℕ} (j i k : Fin n) (hik : ¬ (i = j ↔ k = j))
    (x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
      f (if 0 ≤ x j then x else
        (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) =
    if 0 ≤ x j then f x else
      -f (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)) := by
  by_cases hx : 0 ≤ x j
  · have hx' : ¬ x j < 0 := not_lt.2 hx
    simp [hx, hx']
  · have hx' : x j < 0 := not_le.1 hx
    by_cases hi : i = j
    · have hk : ¬ k = j := fun h => hik ⟨fun _ => h, fun _ => hi⟩
      simp [hx, hx', hi, hk]
    · have hk : k = j := by
        by_contra hk
        exact hik ⟨fun h => absurd h hi, fun h => absurd h hk⟩
      simp [hx, hx', hi, hk]

/-- `C^β` quantity of a reflected matrix entry on the closed ball `B̄(0,ρ)`: at most twice the
closed upper half quantity, for both parities (odd case: the entry vanishes on the plane). -/
theorem gt836_v10b_reflected_entry_le {n : ℕ} (j i k : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : ¬ (i = j ↔ k = j) →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, x j = 0 → f x = 0) :
    (⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal
        |(if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x.1 j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) +
      eHolderNorm β (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ =>
        (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x.1 j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
    2 * ((⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j},
        ENNReal.ofReal |f x|) +
      eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
        f x)) := by
  by_cases hik : (i = j ↔ k = j)
  · have hge : ∀ x : EuclideanSpace ℝ (Fin n),
        (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x j then x else
            (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) =
        f (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) :=
      fun x => gt836_v10b_sign_even j i k hik _ _
    simp only [hge]
    refine (gt836_v10b_even_c0_le j β f).trans ?_
    exact le_mul_of_one_le_left zero_le (by norm_num)
  · have hgo : ∀ x : EuclideanSpace ℝ (Fin n),
        (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) * (if x j < 0 ∧ k = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x j then x else
            (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) =
        if 0 ≤ x j then f x else
          -f (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)) :=
      fun x => gt836_v10b_sign_odd j i k hik x f
    simp only [hgo]
    exact gt836_v10b_odd_c0_le j β hβ0 hβ1 hρ f (hf0 hik)

/-- Single-sign version (reflected divergence datum `Fe i = sign_i · F i ∘ fold`). -/
theorem gt836_v10b_reflected_single_le {n : ℕ} (j i : Fin n) (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    {ρ : ℝ} (hρ : 0 < ρ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : i = j → ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, x j = 0 → f x = 0) :
    (⨆ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, ENNReal.ofReal
        |(if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))|) +
      eHolderNorm β (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ =>
        (if x.1 j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x.1 j then x.1 else
            (WithLp.toLp 2 (fun i => if i = j then -x.1 i else x.1 i) : EuclideanSpace ℝ (Fin n)))) ≤
    2 * ((⨆ x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j},
        ENNReal.ofReal |f x|) +
      eHolderNorm β (fun x : {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ | 0 ≤ y j} =>
        f x)) := by
  by_cases hij : i = j
  · have hgo : ∀ x : EuclideanSpace ℝ (Fin n),
        (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x j then x else
            (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) =
        if 0 ≤ x j then f x else
          -f (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n)) := by
      intro x
      by_cases hx : 0 ≤ x j
      · have hx' : ¬ x j < 0 := not_lt.2 hx
        simp [hx, hx']
      · have hx' : x j < 0 := not_le.1 hx
        simp [hx, hx', hij]
    simp only [hgo]
    exact gt836_v10b_odd_c0_le j β hβ0 hβ1 hρ f (hf0 hij)
  · have hge : ∀ x : EuclideanSpace ℝ (Fin n),
        (if x j < 0 ∧ i = j then (-1 : ℝ) else 1) *
          f (if 0 ≤ x j then x else
            (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) =
        f (if 0 ≤ x j then x else
          (WithLp.toLp 2 (fun i => if i = j then -x i else x i) : EuclideanSpace ℝ (Fin n))) :=
      fun x => by simp [hij]
    simp only [hge]
    refine (gt836_v10b_even_c0_le j β f).trans ?_
    exact le_mul_of_one_le_left zero_le (by norm_num)

/-- Ellipticity is preserved by the sign-reflected coefficients. -/
theorem gt836_v10b_reflected_elliptic {n : ℕ} (j : Fin n) (lam t : ℝ)
    (a : Fin n → Fin n → ℝ)
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, a i k * ξ i * ξ k)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n,
      (if t < 0 ∧ i = j then (-1 : ℝ) else 1) * (if t < 0 ∧ k = j then (-1 : ℝ) else 1) * a i k *
        ξ i * ξ k := by
  let σ : Fin n → ℝ := fun i => if t < 0 ∧ i = j then (-1 : ℝ) else 1
  have hσ : ∀ i, σ i * σ i = 1 := fun i => by
    by_cases h : t < 0 ∧ i = j <;> simp [σ, h]
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => σ i * ξ i)
  have hnorm : ‖η‖ = ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ‖σ i * ξ i‖ ^ 2 = (σ i * σ i) * ‖ξ i‖ ^ 2 := by
      rw [norm_mul, mul_pow, Real.norm_eq_abs (σ i), sq_abs]
      ring
    simp only [η, PiLp.toLp_apply]
    rw [this, hσ, one_mul]
  have h := ha η
  rw [hnorm] at h
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [η, PiLp.toLp_apply, σ]
  ring

end PaperFormalization.Internal

end
