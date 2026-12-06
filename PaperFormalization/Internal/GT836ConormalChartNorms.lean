module

public import PaperFormalization.Internal.GT836ConormalChartBasic

/-! # Conormal chart: norm bookkeeping and Hölder bounds for matrix entries -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_abs_mul_sub_le (x y x' y' : ℝ) :
    |x * y - x' * y'| ≤ |x - x'| * |y| + |x'| * |y - y'| := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem gt836_chart_two_rpow_le {β : ℝ≥0} (hβ1 : β ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    (2 * d) ^ (β : ℝ) ≤ 2 * d ^ (β : ℝ) := by
  rw [Real.mul_rpow zero_le_two hd]
  have h2 : (2 : ℝ) ^ (β : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (β : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hβ1)
      _ = 2 := Real.rpow_one 2
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd _)

theorem gt836_chart_norm1_le {n : ℕ} {β : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : ∀ x ∈ S, ‖f x‖ ≤ a) (h2 : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ b)
    (h3 : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * dist x y ^ (β : ℝ)) :
    (⨆ x : S, ENNReal.ofReal ‖f x‖) + (⨆ x : S, ENNReal.ofReal ‖fderiv ℝ f x‖) +
      eHolderNorm β (fun x : S => fderiv ℝ f x) ≤ ENNReal.ofReal (a + b + c) := by
  rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
  refine add_le_add (add_le_add (gt836_chart_iSup_le (g := fun x => ‖f x‖) h1)
    (gt836_chart_iSup_le (g := fun x => ‖fderiv ℝ f x‖) h2)) ?_
  exact gt836_chart_eHolderNorm_le hc fun x hx y hy => by
    rw [dist_eq_norm]
    exact h3 x hx y hy

theorem gt836_chart_norm0_le {n : ℕ} {β : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : ∀ x ∈ S, |f x| ≤ a)
    (h3 : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ c * dist x y ^ (β : ℝ)) :
    (⨆ x : S, ENNReal.ofReal |f x|) + eHolderNorm β (fun x : S => f x) ≤
      ENNReal.ofReal (a + c) := by
  rw [ENNReal.ofReal_add ha hc]
  refine add_le_add (gt836_chart_iSup_le (g := fun x => |f x|) h1) ?_
  exact gt836_chart_eHolderNorm_le hc fun x hx y hy => by
    rw [Real.dist_eq]
    exact h3 x hx y hy

theorem gt836_chart_entry_bounds {n : ℕ} {β : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {cJ hJ cB hB : ℝ} (hcJ : 0 ≤ cJ) (hcB : 0 ≤ cB)
    (hJb : ∀ y ∈ S, |J y| ≤ cJ)
    (hJh : ∀ y ∈ S, ∀ y' ∈ S, |J y - J y'| ≤ hJ * dist y y' ^ (β : ℝ))
    (hBb : ∀ y ∈ S, ‖B y‖ ≤ cB)
    (hBh : ∀ y ∈ S, ∀ y' ∈ S, ‖B y - B y'‖ ≤ hB * dist y y' ^ (β : ℝ))
    (i k : Fin n) :
    (∀ y ∈ S, |J y * ∑ l, (B y (PiLp.single 2 l (1 : ℝ))) i *
        (B y (PiLp.single 2 l (1 : ℝ))) k| ≤ cJ * (n * cB ^ 2)) ∧
    (∀ y ∈ S, ∀ y' ∈ S,
      |J y * ∑ l, (B y (PiLp.single 2 l (1 : ℝ))) i * (B y (PiLp.single 2 l (1 : ℝ))) k -
        J y' * ∑ l, (B y' (PiLp.single 2 l (1 : ℝ))) i * (B y' (PiLp.single 2 l (1 : ℝ))) k| ≤
      (hJ * (n * cB ^ 2) + cJ * (n * (2 * cB * hB))) * dist y y' ^ (β : ℝ)) := by
  have hcoord : ∀ y ∈ S, ∀ l m : Fin n, |(B y (PiLp.single 2 l (1 : ℝ))) m| ≤ cB := by
    intro y hy l m
    calc |(B y (PiLp.single 2 l (1 : ℝ))) m| = ‖(B y (PiLp.single 2 l (1 : ℝ))) m‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖B y (PiLp.single 2 l (1 : ℝ))‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖B y‖ * ‖(PiLp.single 2 l (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := (B y).le_opNorm _
      _ ≤ cB := by simpa using hBb y hy
  have hcoordh : ∀ y ∈ S, ∀ y' ∈ S, ∀ l m : Fin n,
      |(B y (PiLp.single 2 l (1 : ℝ))) m - (B y' (PiLp.single 2 l (1 : ℝ))) m| ≤
        hB * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy' l m
    calc |(B y (PiLp.single 2 l (1 : ℝ))) m - (B y' (PiLp.single 2 l (1 : ℝ))) m|
        = ‖((B y - B y') (PiLp.single 2 l (1 : ℝ))) m‖ := by
          rw [Real.norm_eq_abs]
          simp
      _ ≤ ‖(B y - B y') (PiLp.single 2 l (1 : ℝ))‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖B y - B y'‖ * ‖(PiLp.single 2 l (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
          (B y - B y').le_opNorm _
      _ ≤ hB * dist y y' ^ (β : ℝ) := by simpa using hBh y hy y' hy'
  have hm : ∀ y ∈ S, |∑ l, (B y (PiLp.single 2 l (1 : ℝ))) i *
      (B y (PiLp.single 2 l (1 : ℝ))) k| ≤ n * cB ^ 2 := by
    intro y hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |(B y (PiLp.single 2 l (1 : ℝ))) i * (B y (PiLp.single 2 l (1 : ℝ))) k|
        ≤ ∑ _l : Fin n, cB ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hcoord y hy l i) (hcoord y hy l k) (abs_nonneg _) hcB
      _ = n * cB ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmh : ∀ y ∈ S, ∀ y' ∈ S,
      |∑ l, (B y (PiLp.single 2 l (1 : ℝ))) i * (B y (PiLp.single 2 l (1 : ℝ))) k -
        ∑ l, (B y' (PiLp.single 2 l (1 : ℝ))) i * (B y' (PiLp.single 2 l (1 : ℝ))) k| ≤
        n * (2 * cB * hB) * dist y y' ^ (β : ℝ) := by
    intro y hy y' hy'
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set d := dist y y' ^ (β : ℝ)
    calc ∑ l, |(B y (PiLp.single 2 l (1 : ℝ))) i * (B y (PiLp.single 2 l (1 : ℝ))) k -
          (B y' (PiLp.single 2 l (1 : ℝ))) i * (B y' (PiLp.single 2 l (1 : ℝ))) k|
        ≤ ∑ _l : Fin n, (2 * cB * hB) * d := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine (gt836_chart_abs_mul_sub_le _ _ _ _).trans ?_
          have h1 := hcoordh y hy y' hy' l i
          have h2 := hcoordh y hy y' hy' l k
          have h3 := hcoord y hy l k
          have h4 := hcoord y' hy' l i
          have hd0 : 0 ≤ hB * d := (abs_nonneg _).trans h1
          calc _ ≤ (hB * d) * cB + cB * (hB * d) :=
                add_le_add (mul_le_mul h1 h3 (abs_nonneg _) hd0)
                  (mul_le_mul h4 h2 (abs_nonneg _) hcB)
            _ = (2 * cB * hB) * d := by ring
      _ = n * (2 * cB * hB) * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  constructor
  · intro y hy
    rw [abs_mul]
    exact mul_le_mul (hJb y hy) (hm y hy) (abs_nonneg _) hcJ
  · intro y hy y' hy'
    refine (gt836_chart_abs_mul_sub_le _ _ _ _).trans ?_
    have h1 := hJh y hy y' hy'
    have h2 := hmh y hy y' hy'
    have h3 := hm y hy
    have h4 := hJb y' hy'
    have hd0 : 0 ≤ hJ * dist y y' ^ (β : ℝ) := (abs_nonneg _).trans h1
    calc _ ≤ (hJ * dist y y' ^ (β : ℝ)) * (n * cB ^ 2) +
          cJ * (n * (2 * cB * hB) * dist y y' ^ (β : ℝ)) :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) hd0)
            (mul_le_mul h4 h2 (abs_nonneg _) hcJ)
      _ = _ := by ring

end PaperFormalization.Internal

end
