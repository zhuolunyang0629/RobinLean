module

public import PaperFormalization.Internal.Section4TraceFibreEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Section 4 trace fibres: Bounds

The literal face traces are L2 on the horizontal ball. Identifying the closed-interval
representative endpoints transfers the existing endpoint-to-average estimates to the exact
htr0 and htr1 shapes used in the conditional estimate.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section4_trace_fibre_bounds {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W) :
    let X := section4FlatteningAnchorX ε h a Q
    let V : E n → ℝ := fun y => u.val.fst (X y)
    let DV : E n → E n := fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
    let v := fun t z => V (Q.symm (WithLp.toLp 2 (t, z)))
    let d := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
    let tr := fun (i : Fin 2) t => Section2.boundary_trace n hn W hb hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
    ∀ b : E (n - 1) → ℝ,
      (∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
        b t = (2 * ε)⁻¹ * ∫ z in Ioo (-ε) ε, v t z) →
      (∀ i, MemLp (tr i) 2 (volume.restrict (Metric.ball 0 R))) ∧
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R), ∀ i : Fin 2,
        ENNReal.ofReal |tr i t - b t| ≤ ENNReal.ofReal (2 * ε) *
          eLpNorm (d t) ∞ (volume.restrict (Ioo (-ε) ε)) := by
  intro X V DV v d tr b hbavg
  refine ⟨fun i => section4_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hgeom W hb hl hW u i, ?_⟩
  have hdata := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY u
  have hcY : (Y : Set _) = {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} := hY
  have hVm : MemLp V 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hcY]
    exact hdata.1
  have hGm : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hcY]
    exact hdata.2.1
  have hAC := ae_continuous_fibre_representative_of_memLp Q hR hε V DV hVm hGm Y hcY hdata.2.2
  have hends := section4_trace_fibre_endpoints hn hε hR hc₁ hc₂ h hgeom a Q W Y hb hl hW hY u
  filter_upwards [hAC, hends, hbavg] with t ht he hbmean
  exact ht.2.elim fun w hw => by
    have heq := he w hw.1 hw.2.1 hw.2.2.1
    have htop : ε ∈ Icc (-ε) ε := ⟨by linarith only [hε], le_rfl⟩
    have hbottom : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith only [hε]⟩
    intro i
    fin_cases i
    · have hbound := hw.2.2.2.2 ε htop
      rw [heq.1, ← hbmean] at hbound
      exact hbound
    · have hbound := hw.2.2.2.2 (-ε) hbottom
      rw [heq.2, ← hbmean] at hbound
      exact hbound

end PaperFormalization.Internal

end
