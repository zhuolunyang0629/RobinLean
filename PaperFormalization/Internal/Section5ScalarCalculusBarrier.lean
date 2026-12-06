module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Derivatives and the exact residual of the regularized radial barrier. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_zero_barrier : ∀ (d : ℕ) (ε γ a : ℝ), 0 < ε → 0 < γ →
    a ^ 2 + (d : ℝ) * a = 2 / γ →
    let w : ℝ → ℝ := fun r => (ε + r ^ 2) ^ (a / 2)
    ∀ r : ℝ, 0 < r →
      deriv w r = a * r * (ε + r ^ 2) ^ (a / 2 - 1) ∧
      deriv (deriv w) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv w r -
        2 / (γ * (ε + r ^ 2)) * w r =
          -a ^ 2 * ε * (ε + r ^ 2) ^ (a / 2 - 2) := by
  intro d ε γ a hε hγ hquad w r hr
  change deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2)) r =
      a * r * (ε + r ^ 2) ^ (a / 2 - 1) ∧
    deriv (deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2))) r +
      (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
        deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2)) r -
      2 / (γ * (ε + r ^ 2)) * (ε + r ^ 2) ^ (a / 2) =
        -a ^ 2 * ε * (ε + r ^ 2) ^ (a / 2 - 2)
  have hbase (x : ℝ) : HasDerivAt (fun y : ℝ => ε + y ^ 2) (2 * x) x := by
    have hpow := (hasDerivAt_id x).pow 2
    have hfun : id ^ 2 = fun y : ℝ => y ^ 2 := by funext y; rfl
    rw [hfun] at hpow
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hpow
    exact hpow.const_add ε
  have hfirstAt (x : ℝ) : HasDerivAt
      (fun y : ℝ => (ε + y ^ 2) ^ (a / 2))
      (a * x * (ε + x ^ 2) ^ (a / 2 - 1)) x := by
    have h := (hbase x).rpow_const (p := a / 2)
      (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hε (sq_nonneg x))))
    convert h using 1
    ring
  have hfirstFun : deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2)) =
      fun x => a * x * (ε + x ^ 2) ^ (a / 2 - 1) := by
    funext x
    exact (hfirstAt x).deriv
  have hlinearAt (x : ℝ) : HasDerivAt (fun y : ℝ => a * y) a x := by
    exact hasDerivAt_const_mul a
  have hpowerAt (x : ℝ) : HasDerivAt
      (fun y : ℝ => (ε + y ^ 2) ^ (a / 2 - 1))
      (2 * x * (a / 2 - 1) * (ε + x ^ 2) ^ (a / 2 - 2)) x := by
    have h := (hbase x).rpow_const (p := a / 2 - 1)
      (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hε (sq_nonneg x))))
    convert h using 1
    ring
  have hsecondAt (x : ℝ) : HasDerivAt
      (fun y : ℝ => a * y * (ε + y ^ 2) ^ (a / 2 - 1))
      (a * (ε + x ^ 2) ^ (a / 2 - 1) +
        a * x * (2 * x * (a / 2 - 1) * (ε + x ^ 2) ^ (a / 2 - 2))) x := by
    convert (hlinearAt x).mul (hpowerAt x) using 1
  have hsecondFun : deriv (deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2))) =
      fun x => a * (ε + x ^ 2) ^ (a / 2 - 1) +
        a * x * (2 * x * (a / 2 - 1) * (ε + x ^ 2) ^ (a / 2 - 2)) := by
    rw [hfirstFun]
    funext x
    exact (hsecondAt x).deriv
  have hfirst : deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2)) r =
      a * r * (ε + r ^ 2) ^ (a / 2 - 1) := (hfirstAt r).deriv
  have hsecond : deriv (deriv (fun x : ℝ => (ε + x ^ 2) ^ (a / 2))) r =
      a * (ε + r ^ 2) ^ (a / 2 - 1) +
        a * r * (2 * r * (a / 2 - 1) * (ε + r ^ 2) ^ (a / 2 - 2)) := by
    exact congrArg (fun f : ℝ → ℝ => f r) hsecondFun
  refine ⟨hfirst, ?_⟩
  rw [hsecond, hfirst]
  let f : ℝ := ε + r ^ 2
  let P : ℝ := f ^ (a / 2 - 2)
  have hf : 0 < f := by dsimp [f]; positivity
  have hP : P = (ε + r ^ 2) ^ (a / 2 - 2) := rfl
  have hpow1 : f ^ (a / 2 - 1) = P * f := by
    dsimp [P]
    calc
      f ^ (a / 2 - 1) = f ^ ((a / 2 - 2) + 1) := by congr 1; ring
      _ = f ^ (a / 2 - 2) * f ^ 1 := Real.rpow_add hf _ _
      _ = f ^ (a / 2 - 2) * f := by rw [Real.rpow_one]
  have hpow2 : f ^ (a / 2) = P * f ^ 2 := by
    dsimp [P]
    calc
      f ^ (a / 2) = f ^ ((a / 2 - 2) + 2) := by congr 1; ring
      _ = f ^ (a / 2 - 2) * f ^ (2 : ℝ) := Real.rpow_add hf _ _
      _ = f ^ (a / 2 - 2) * f ^ 2 := by rw [Real.rpow_two]
  rw [hpow1, hpow2, ← hP]
  have hdivr : (((d : ℝ) - 1) / r) * (a * r * (P * f)) =
      a * ((d : ℝ) - 1) * P * f := by
    field_simp [ne_of_gt hr]
  have hdivf : (2 * r / f) * (a * r * (P * f)) = 2 * a * r ^ 2 * P := by
    field_simp [ne_of_gt hf]
  have hdivγ : (2 / (γ * f)) * (P * f ^ 2) = (2 / γ) * P * f := by
    field_simp [ne_of_gt hγ, ne_of_gt hf]
  rw [add_mul, hdivr, hdivf, hdivγ]
  have hcoef : a + a * ((d : ℝ) - 1) - 2 / γ = -a ^ 2 := by
    nlinarith [hquad]
  have hcoef₂ : 2 * a * (a / 2 - 1) + 2 * a = a ^ 2 := by ring
  calc
    a * (P * f) + a * r * (2 * r * (a / 2 - 1) * P) +
        (a * ((d : ℝ) - 1) * P * f + 2 * a * r ^ 2 * P) -
        (2 / γ) * P * f =
      P * ((a + a * ((d : ℝ) - 1) - 2 / γ) * f +
        (2 * a * (a / 2 - 1) + 2 * a) * r ^ 2) := by ring
    _ = P * (-a ^ 2 * f + a ^ 2 * r ^ 2) := by rw [hcoef, hcoef₂]
    _ = -a ^ 2 * ε * P := by dsimp [f]; ring

end PaperFormalization.Internal
