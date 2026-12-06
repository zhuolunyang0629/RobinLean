module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Theorem 1.2, setup core: the `L^∞` bound

`|v| ≤ 5` on `U` for a continuous representative of `u₊`: the `L^∞` bound of the Robin solution by the datum,
`‖φ‖_∞ ≤ sup_{∂B₅} |x₁| ≤ 5`, and continuity on the open set `U`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section7_setupA_supNorm_x1_le (n : ℕ) (hn : 2 ≤ n) :
    Section3.section3SupNorm (frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n)))) (fun x => x (t7i1 n hn)) ≤
      ENNReal.ofReal 5 := by
  unfold Section3.section3SupNorm
  refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 5 := by
    have h1 : (x : EuclideanSpace ℝ (Fin n)) ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 5) := x.2
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)] at h1
    simpa using h1
  rw [← hx]
  exact PiLp.norm_apply_le _ _

theorem section7_t7_setupA_linf : t7_setupA_linf_statement := by
  intro n hn γ k ε u hsol v hv hvae
  refine hsol.elim fun hγ hsol => ?_
  refine hsol.elim fun hk hsol => ?_
  refine hsol.elim fun hε hsol => ?_
  refine hsol.elim fun hΩb hsol => ?_
  refine hsol.elim fun hΩl hsol => ?_
  refine hsol.elim fun hDl hsol => ?_
  refine hsol.elim fun hDi hsol => ?_
  refine hsol.elim fun hcl hsol => ?_
  refine hsol.elim fun hgv hsol => ?_
  refine hsol.elim fun φ hsol => ?_
  have hlinf := section2_linf_bound_of_robin_solution n hn (t7Ω n) (t7D n hn ε) hΩb hΩl hDl hDi hcl
    ⟨ε, hε, hgv⟩ (Metric.isConnected_ball (by norm_num)) (fun i => Metric.isConnected_ball one_pos) γ hγ k hk φ u hsol.2
  dsimp only at hlinf
  have hess := section5_ess_sup_le_sup n (t7Ω n) φ (fun x => x (t7i1 n hn)) hsol.1.symm
  have hφ5 := hess.trans (section7_setupA_supNorm_x1_le n hn)
  exact section5_uh_final_abs_le_of_eLpNorm ((t7Ω n).isOpen.sdiff isClosed_closure) hv hvae
    (by norm_num) (hlinf.1.trans hφ5)

end PaperFormalization.Internal

end
