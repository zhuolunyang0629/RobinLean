module

public import PaperFormalization.Internal.Section7MainProjStatements
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The one-dimensional first-mode identity

With `ψ(r) = r η(r²)` (`r > 0`), `ρ = r^{n−2}(ε+r²)`, `c = (n−2)/r² + 2/(γ(ε+r²))`:
`(ρψ′)′ − ρcψ = r^{n−1} m(r²)`, where `m` is the radial profile of `div((ε+|t|²)∇Φ) − 2γ⁻¹Φ = t₁ m(|t|²)`,
`Φ(t) = η(|t|²) t₁` (Cartesian side: `Section7MainProjCartesian`). -/

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology
namespace PaperFormalization.Internal

theorem section7_proj_deriv_psi (ψ η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hψη : ∀ r, 0 < r → ψ r = r * η (r ^ 2)) (x : ℝ) (hx : 0 < x) :
    deriv ψ x = η (x ^ 2) + 2 * x ^ 2 * deriv η (x ^ 2) := by
  have hd : Differentiable ℝ η := hη.differentiable (by simp)
  have hev : (fun y => y * η (y ^ 2)) =ᶠ[𝓝 x] ψ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hψη y hy).symm
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hcomp : HasDerivAt (fun y => η (y ^ 2)) (deriv η (x ^ 2) * (2 * x)) x :=
    (hd (x ^ 2)).hasDerivAt.comp x hsq
  have h := (hasDerivAt_id x).mul hcomp
  have h' : HasDerivAt ψ (1 * η (x ^ 2) + x * (deriv η (x ^ 2) * (2 * x))) x :=
    h.congr_of_eventuallyEq hev.symm
  rw [h'.deriv]
  ring

theorem section7_proj_radial_identity (n : ℕ) (hn : 2 ≤ n) (ε γ : ℝ) (hε : 0 < ε)
    (ψ η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hψη : ∀ r, 0 < r → ψ r = r * η (r ^ 2))
    (r : ℝ) (hr : 0 < r) :
    deriv (fun r => r ^ (n - 2) * (ε + r ^ 2) * deriv ψ r) r -
        r ^ (n - 2) * (ε + r ^ 2) * (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * ψ r =
      r ^ (n - 1) * section7_proj_m n ε γ η (r ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk2 : k + 2 - 2 = k := by omega
  have hk1 : k + 2 - 1 = k + 1 := by omega
  rw [hk2, hk1]
  have hd : Differentiable ℝ η := hη.differentiable (by simp)
  have hη1c : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hd1 : Differentiable ℝ (deriv η) := hη1c.differentiable (by simp)
  have hev : (fun y => y ^ k * (ε + y ^ 2) * (η (y ^ 2) + 2 * y ^ 2 * deriv η (y ^ 2))) =ᶠ[𝓝 r]
      (fun y => y ^ k * (ε + y ^ 2) * deriv ψ y) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    rw [section7_proj_deriv_psi ψ η hη hψη y hy]
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hpk : HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * r ^ (k - 1)) r := hasDerivAt_pow k r
  have hρ : HasDerivAt (fun y : ℝ => y ^ k * (ε + y ^ 2))
      ((k : ℝ) * r ^ (k - 1) * (ε + r ^ 2) + r ^ k * (2 * r)) r :=
    hpk.mul (hsq.const_add ε)
  have he0 : HasDerivAt (fun y => η (y ^ 2)) (deriv η (r ^ 2) * (2 * r)) r :=
    (hd (r ^ 2)).hasDerivAt.comp r hsq
  have he1 : HasDerivAt (fun y => deriv η (y ^ 2)) (deriv (deriv η) (r ^ 2) * (2 * r)) r := by
    have h1 : HasDerivAt (deriv η) (deriv (deriv η) (r ^ 2)) (r ^ 2) := (hd1 (r ^ 2)).hasDerivAt
    exact HasDerivAt.comp (h := fun y : ℝ => y ^ 2) r h1 hsq
  have hinner : HasDerivAt (fun y => η (y ^ 2) + 2 * y ^ 2 * deriv η (y ^ 2))
      (deriv η (r ^ 2) * (2 * r) + (2 * (2 * r) * deriv η (r ^ 2) +
        2 * r ^ 2 * (deriv (deriv η) (r ^ 2) * (2 * r)))) r :=
    he0.add ((hsq.const_mul 2).mul he1)
  have hall := (hρ.mul hinner).congr_of_eventuallyEq hev.symm
  rw [hall.deriv, hψη r hr]
  have hkr : (k : ℝ) * r ^ (k - 1) = (k : ℝ) * r ^ k / r := by
    rcases k with _ | k
    · simp
    · rw [pow_succ]; field_simp; simp
  rw [hkr]
  unfold section7_proj_m
  push_cast
  have hr0 : r ≠ 0 := hr.ne'
  have hεr : ε + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end PaperFormalization.Internal

end
