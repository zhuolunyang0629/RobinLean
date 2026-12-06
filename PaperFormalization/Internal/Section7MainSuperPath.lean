module

public import PaperFormalization.Internal.Section7MainStatementsBranch

/-! # Section7MainSuperPath

The last step shared by the supercritical assembly and the critical assembly of Theorem 1.2: the pointwise sign bound at `x₁ = 0` (`v` vanishes on
`U ∩ {x₁ = 0}`), then the path estimate at a gap point over `|t| ≤ 4√ε`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The pointwise sign bound and the path estimate: for a `C¹` representative `v` of the solution (`γ ≥ 1`, `ε < 1/64`) and a gap point
`(t, z)` over `|t| ≤ 4√ε`, `|v(t, z)| / (10√ε) ≤ sup_{Ω_{5√ε}} |∇v|`. -/
theorem section7_super_path_lower (hPATH : t7_path_statement)
    (hSIGN : t7_pointwise_linear_statement) (hLL : linear_lower_statement)
    (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : 1 ≤ γ) (k : Fin 2 → ℝ) (ε : ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace (t7Ω n) (t7D n hn ε 0) (t7D n hn ε 1)))
    (hε : 0 < ε) (hε64 : ε < 1 / 64) (hsol : t7Sol n hn γ k ε u)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiffOn ℝ 1 v (t7U n hn ε))
    (hae : v =ᵐ[volume.restrict (t7U n hn ε)] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) (ht : ‖t‖ ≤ 4 * Real.sqrt ε)
    (hz : |z| < ε / 2 + t7hgr ‖t‖) :
    ENNReal.ofReal (|v (t7Lift n t z)| / (10 * Real.sqrt ε)) ≤
      Section3.section3SupNorm (t7narrow n hn ε (5 * Real.sqrt ε)) (fderiv ℝ v) := by
  refine hPATH n hn ε hε hε64 v hv ?_ t z ht hz
  intro x hx hx1
  have hS := (hSIGN hLL n hn γ hγ k ε u (by linarith) hsol).1 v hv.continuousOn hae x hx
  have h1 := hS.1 (le_of_eq hx1.symm)
  have h2 := hS.2 (le_of_eq hx1)
  linarith

end PaperFormalization.Internal

end
