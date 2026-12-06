module

public import PaperFormalization.Internal.Section4TraceFibreSmooth
import Mathlib.Tactic.NormNum

/-! # Section 4 trace fibres: Endpoints

Endpoint identification for arbitrary H1 functions. Approximate in the H1 graph by ambient
smooth compactly supported functions, transport both L2 errors to the cylinder, and pass
to a subsequence with fibre L1 and face trace errors tending to zero.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section4_trace_fibre_endpoints {n : ℕ} {ε R c₁ c₂ : ℝ}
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
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      ∀ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-ε) ε)] v t →
        ContinuousOn w (Icc (-ε) ε) →
        (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
          w z₂ - w z₁ = ∫ z in z₁..z₂, d t z) →
        w ε = tr 0 t ∧ w (-ε) = tr 1 t := by
  intro X V DV v d tr
  let μ : Measure (E (n - 1)) := volume.restrict (Metric.ball 0 R)
  let ν : Measure ℝ := volume.restrict (Ioo (-ε) ε)
  let Vu (w : PaperFormalization.Sobolev.h1_subspace W) : E n → ℝ :=
    fun y => w.val.fst (X y)
  let Gu (w : PaperFormalization.Sobolev.h1_subspace W) : E n → E n :=
    fun y => (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (w.val.snd (X y))
  let fu (w : PaperFormalization.Sobolev.h1_subspace W) : E (n - 1) × ℝ → ℝ :=
    fun p => Vu w (Q.symm (WithLp.toLp 2 p))
  let du (w : PaperFormalization.Sobolev.h1_subspace W) : E (n - 1) × ℝ → ℝ :=
    fun p => (Q (Gu w (Q.symm (WithLp.toLp 2 p)))).snd
  let tru (w : PaperFormalization.Sobolev.h1_subspace W) (i : Fin 2) (t : E (n - 1)) :=
    Section2.boundary_trace n hn W hb hl w
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  have hcY : (Y : Set _) = {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} := hY
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hdata (w : PaperFormalization.Sobolev.h1_subspace W) :=
    section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY w
  have hVm (w : PaperFormalization.Sobolev.h1_subspace W) : MemLp (Vu w) 2
      (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hcY]
    exact (hdata w).1
  have hGm (w : PaperFormalization.Sobolev.h1_subspace W) : MemLp (Gu w) 2
      (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hcY]
    exact (hdata w).2.1
  have hchart := section4_fibreChart_measurePreserving Q R ε
  have hfm (w : PaperFormalization.Sobolev.h1_subspace W) : MemLp (fu w) 2 (μ.prod ν) :=
    (hVm w).comp_measurePreserving hchart
  have hdm (w : PaperFormalization.Sobolev.h1_subspace W) : MemLp (du w) 2 (μ.prod ν) :=
    (((hGm w).comp_measurePreserving hchart).continuousLinearMap_comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).prodLp_snd
  have htm (w : PaperFormalization.Sobolev.h1_subspace W) (i : Fin 2) :
      MemLp (tru w i) 2 μ :=
    section4_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hgeom W hb hl hW w i
  have hslice (w : PaperFormalization.Sobolev.h1_subspace W) :=
    ae_continuous_fibre_representative_of_memLp Q hR hε (Vu w) (Gu w)
      (hVm w) (hGm w) Y hcY (hdata w).2.2
  exact (section4TraceFibre_exists_smooth_h1_sequence_tendsto hb hl u).elim fun U hU =>
    hU.elim fun f hf => by
      have hconv := section4_anchor_pullback_tendsto hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY
        u U hf.1
      have hVlim : Tendsto (fun k => (eLpNorm (fun y => Vu (U k) y - Vu u y) 2
          (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})).toReal)
          atTop (𝓝 0) := by
        rw [← hcY]
        exact hconv.1
      have hGlim : Tendsto (fun k => (eLpNorm (fun y => Gu (U k) y - Gu u y) 2
          (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})).toReal)
          atTop (𝓝 0) := by
        rw [← hcY]
        exact hconv.2
      have hflim : Tendsto (fun k => (eLpNorm (fun p => fu u p - fu (U k) p) 2
          (μ.prod ν)).toReal) atTop (𝓝 0) := by
        have heq (k : ℕ) : eLpNorm (fun p => fu u p - fu (U k) p) 2 (μ.prod ν) =
            eLpNorm (fun y => Vu (U k) y - Vu u y) 2 (volume.restrict
              {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
          calc
            _ = eLpNorm (fu u - fu (U k)) 2 (μ.prod ν) :=
              eLpNorm_congr_ae (Filter.Eventually.of_forall fun p => rfl)
            _ = eLpNorm (fu (U k) - fu u) 2 (μ.prod ν) := eLpNorm_sub_comm _ _ _ _
            _ = eLpNorm ((Vu (U k) - Vu u) ∘
                (fun p : E (n - 1) × ℝ => Q.symm (WithLp.toLp 2 p))) 2 (μ.prod ν) :=
              eLpNorm_congr_ae (Filter.Eventually.of_forall fun p => rfl)
            _ = _ := eLpNorm_comp_measurePreserving (g := Vu (U k) - Vu u)
              ((hVm (U k)).sub (hVm u)).aestronglyMeasurable hchart
        simpa only [heq] using hVlim
      have hdlim : Tendsto (fun k => (eLpNorm (fun p => du u p - du (U k) p) 2
          (μ.prod ν)).toReal) atTop (𝓝 0) := by
        have hv := tendsto_eLpNorm_fibre_vertical_zero Q R ε
          (fun k y => Gu (U k) y - Gu u y)
          (fun k => (hGm (U k)).sub (hGm u)) hGlim
        have heq (k : ℕ) : eLpNorm (fun p => du u p - du (U k) p) 2 (μ.prod ν) =
            eLpNorm (fun p => (Q (Gu (U k) (Q.symm (WithLp.toLp 2 p)) -
              Gu u (Q.symm (WithLp.toLp 2 p)))).snd) 2 (μ.prod ν) := by
          calc
            _ = eLpNorm (du u - du (U k)) 2 (μ.prod ν) :=
              eLpNorm_congr_ae (Filter.Eventually.of_forall fun p => rfl)
            _ = eLpNorm (du (U k) - du u) 2 (μ.prod ν) := eLpNorm_sub_comm _ _ _ _
            _ = _ := eLpNorm_congr_ae (Filter.Eventually.of_forall fun p => by
              simp only [Pi.sub_apply, du, map_sub, WithLp.sub_snd])
        simpa only [heq] using hv
      have hFlim := section4TraceFibre_tendsto_integral_norm_zero_of_tendsto_eLpNorm_two
        (fun k => (hfm u).sub (hfm (U k))) hflim
      have hDlim := section4TraceFibre_tendsto_integral_norm_zero_of_tendsto_eLpNorm_two
        (fun k => (hdm u).sub (hdm (U k))) hdlim
      have hTlim (i : Fin 2) := section4TraceFibre_tendsto_integral_norm_zero_of_tendsto_eLpNorm_two
        (fun k => (htm (U k) i).sub (htm u i))
        (section4_trace_face_tendsto hn a Q ε R c₁ c₂ hε hc₁ h hgeom W hb hl hW u U hf.1 i)
      have hreps (k : ℕ) : ∀ᵐ t ∂μ,
          IntegrableOn (fun z => fu (U k) (t, z)) (Ioo (-ε) ε) ∧
          IntegrableOn (fun z => du (U k) (t, z)) (Ioo (-ε) ε) ∧
          ∃ q : ℝ → ℝ,
            q =ᵐ[ν] (fun z => fu (U k) (t, z)) ∧ ContinuousOn q (Icc (-ε) ε) ∧
            (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε,
              q z₂ - q z₁ = ∫ z in z₁..z₂, du (U k) (t, z)) ∧
            q ε = tru (U k) 0 t ∧ q (-ε) = tru (U k) 1 t := by
        have hsm := section4_trace_fibre_endpoints_of_smooth hn hε hR hc₁ hc₂ h hgeom a Q W Y
          hb hl hW hY (U k) (f k) (hf.2 k).1 (hf.2 k).2.1 (hf.2 k).2.2
        filter_upwards [hslice (U k), ((hfm (U k)).integrable (by norm_num)).prod_right_ae,
          ((hdm (U k)).integrable (by norm_num)).prod_right_ae, hsm] with t ht hfi hdi hs
        refine ⟨hfi, hdi, ?_⟩
        exact ht.2.imp fun q hq =>
          ⟨hq.1, hq.2.1, hq.2.2.1, (hs q hq.1 hq.2.1).1, (hs q hq.1 hq.2.1).2⟩
      have hends := section4TraceFibre_ae_fibre_endpoints_of_integral_approximation hε (fu u) (du u)
        (fun k => fu (U k)) (fun k => du (U k)) (tru u) (fun k => tru (U k))
        (fun k => ((hfm u).sub (hfm (U k))).integrable (by norm_num))
        (fun k => ((hdm u).sub (hdm (U k))).integrable (by norm_num))
        (fun k i => ((htm (U k) i).sub (htm u i)).integrable (by norm_num))
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hFlim)
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hDlim)
        (fun i => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hTlim i) hreps
      filter_upwards [hends, ((hfm u).integrable (by norm_num)).prod_right_ae,
        ((hdm u).integrable (by norm_num)).prod_right_ae] with t ht hfi hdi
      intro w hw hc hFTC
      exact ht w hfi hdi hw hc hFTC

end PaperFormalization.Internal

end
