module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Positivity

/-! # Theorem 1.5, general iteration: the iteration scheme

An abstract finite iteration of gradient bounds `B K e` (constant `K`, exponent `e`), and the exponent
arithmetic of the mesh `s_k = 1/2 − kτ/2` (`p_k = 1 + τ − 2 s_k = (k+1)τ`): below the crossing
`min(a, p_k) = p_k` gives the next exponent `−s_{k+1}`; at the last step `min(a, p_N) = a`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Finite iteration: from the initial bound `B K₀ (e 0)`, the steps `B K' (e j) ⇒ B C (f j)`
(`f j = e (j+1)` below `N`, `f N = efin`) and monotonicity in the constant. -/
theorem section5_iterg_induction (B : ℝ → ℝ → Prop) (K₀ : ℝ) (N : ℕ) (e f : ℕ → ℝ) (efin : ℝ)
    (hmono : ∀ K K' x, K ≤ K' → B K x → B K' x) (h0 : B K₀ (e 0))
    (hstep : ∀ j, j ≤ N → ∀ K', K₀ ≤ K' → B K' (e j) → ∃ C, 0 < C ∧ B C (f j))
    (hf : ∀ j, j < N → f j = e (j + 1)) (hfN : f N = efin) :
    ∃ C, 0 < C ∧ B C efin := by
  have key : ∀ j, j ≤ N → ∃ K', K₀ ≤ K' ∧ B K' (e j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨K₀, le_rfl, h0⟩
    | succ j ih =>
      intro hj
      have hx := ih (by omega)
      obtain ⟨K', hK', hB⟩ := hx
      have hy := hstep j (by omega) K' hK' hB
      obtain ⟨C, -, hC⟩ := hy
      refine ⟨max K₀ C, le_max_left _ _, ?_⟩
      rw [← hf j (by omega)]
      exact hmono C _ _ (le_max_right _ _) hC
  have hx := key N le_rfl
  obtain ⟨K', hK', hB⟩ := hx
  have hy := hstep N le_rfl K' hK' hB
  obtain ⟨C, hC, hBC⟩ := hy
  exact ⟨C, hC, hfN ▸ hBC⟩

/-- Below the crossing (`j < N`, `Nτ < a`): `(min(a, p_j) − 1)/2 = −s_{j+1}`. -/
theorem section5_iterg_exp_step {a τ : ℝ} {N j : ℕ} (hτ : 0 < τ) (hN : (N : ℝ) * τ < a)
    (hj : j < N) :
    (min a (1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2)) - 1) / 2 =
      -((1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) * τ / 2) := by
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have h1 : ((j : ℝ) + 1) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hj' hτ.le
  have e1 : 1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) = ((j : ℝ) + 1) * τ := by ring
  have hp : 1 + τ - 2 * ((1 / 2 : ℝ) - (j : ℝ) * τ / 2) ≤ a := by rw [e1]; linarith
  rw [min_eq_right hp, e1]
  push_cast
  ring

/-- At the last step (`a < (N+1)τ`): `(min(a, p_N) − 1)/2 = (a − 1)/2`. -/
theorem section5_iterg_exp_last {a τ : ℝ} {N : ℕ} (hN : a < ((N : ℝ) + 1) * τ) :
    (min a (1 + τ - 2 * ((1 / 2 : ℝ) - (N : ℝ) * τ / 2)) - 1) / 2 = (a - 1) / 2 := by
  have e1 : 1 + τ - 2 * ((1 / 2 : ℝ) - (N : ℝ) * τ / 2) = ((N : ℝ) + 1) * τ := by ring
  rw [e1, min_eq_left hN.le]

end PaperFormalization.Internal

end
