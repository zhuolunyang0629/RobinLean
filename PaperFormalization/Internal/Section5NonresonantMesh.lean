module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_nonresonant_mesh : ∀ (a σ : ℝ), 0 < a → a ≤ 1 → 0 < σ →
    ∃ (τ δ : ℝ) (N : ℕ), 0 < τ ∧ τ ≤ σ ∧ 0 < δ ∧
      (N : ℝ) * τ < a ∧ a < ((N : ℝ) + 1) * τ ∧
      (∀ k : ℕ, k ≤ N →
        0 ≤ (1 / 2 : ℝ) - (k : ℝ) * τ / 2 ∧
        (1 / 2 : ℝ) - (k : ℝ) * τ / 2 ≤ 1 / 2 ∧
        δ ≤ |1 + τ - 2 * ((1 / 2 : ℝ) - (k : ℝ) * τ / 2) - a|) ∧
      (a < 1 → τ < 1 - a) := by
  intro a σ ha ha1 hσ
  let q : ℝ := if a < 1 then min σ (1 - a) else σ
  have hqpos : 0 < q := by
    dsimp [q]
    split_ifs with ha1'
    · exact lt_min hσ (by linarith)
    · exact hσ
  have hqσ : q ≤ σ := by
    dsimp [q]
    split_ifs with ha1'
    · exact min_le_left _ _
    · exact le_rfl
  have hqgap : a < 1 → q ≤ 1 - a := by
    intro ha'
    simp [q, ha']
  obtain ⟨N, hN⟩ := exists_nat_gt (a / q)
  have hNcross : a < q * (N : ℝ) := by
    have hNcross' : a < (N : ℝ) * q := (div_lt_iff₀ hqpos).mp hN
    simpa [mul_comm] using hNcross'
  let τ : ℝ := 2 * a / (2 * (N : ℝ) + 1)
  let δ : ℝ := τ / 2
  have hden : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hτpos : 0 < τ := by
    dsimp [τ]
    positivity
  have hτq : τ < q := by
    dsimp [τ]
    rw [div_lt_iff₀ hden]
    nlinarith [hNcross, hqpos]
  have hτσ : τ ≤ σ := le_of_lt (hτq.trans_le hqσ)
  have hτsmall : a < 1 → τ < 1 - a := by
    intro ha'
    exact hτq.trans_le (hqgap ha')
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hτden : τ * (2 * (N : ℝ) + 1) = 2 * a := by
    dsimp [τ]
    field_simp
  have hlow : (N : ℝ) * τ < a := by nlinarith [hτden]
  have hupp : a < ((N : ℝ) + 1) * τ := by nlinarith [hτden]
  have hgaplo : a - (N : ℝ) * τ = δ := by
    dsimp [δ]
    nlinarith [hτden]
  have hgaphi : ((N : ℝ) + 1) * τ - a = δ := by
    dsimp [δ]
    nlinarith [hτden]
  refine ⟨τ, δ, N, hτpos, hτσ, hδpos, hlow, hupp, ?_, hτsmall⟩
  intro k hk
  have hkt : (k : ℝ) * τ ≤ (N : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτpos.le
  have hksmall : (k : ℝ) * τ < 1 := lt_of_le_of_lt hkt (lt_of_lt_of_le hlow ha1)
  have hknonneg : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτpos.le
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hrewrite :
      1 + τ - 2 * ((1 / 2 : ℝ) - (k : ℝ) * τ / 2) - a = ((k : ℝ) + 1) * τ - a := by
    ring
  rw [hrewrite]
  by_cases hkN : k = N
  · subst k
    rw [hgaphi]
    rw [abs_of_pos hδpos]
  · have hklt : k < N := Nat.lt_of_le_of_ne hk hkN
    have hkplus : (k : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.add_one_le_iff.mpr hklt
    have hmul : ((k : ℝ) + 1) * τ ≤ (N : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hkplus hτpos.le
    have hbelow : ((k : ℝ) + 1) * τ < a := lt_of_le_of_lt hmul hlow
    have hneg : ((k : ℝ) + 1) * τ - a < 0 := by linarith
    calc
      δ = a - (N : ℝ) * τ := by rw [hgaplo]
      _ ≤ a - ((k : ℝ) + 1) * τ := by linarith
      _ = |((k : ℝ) + 1) * τ - a| := by rw [abs_of_neg hneg]; ring

end PaperFormalization.Internal

end
