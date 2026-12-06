module

public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Internal.Section2SepHolderPatch
import PaperFormalization.Internal.Section2MatrixHolder
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2SepHolderTransfer
import PaperFormalization.Internal.GT836BundleRL
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.Section2RegHelpersTraceContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separated Hölder estimate, variable `γ`: a boundary patch at a frontier point of one placed inclusion

Variable-`γ` copy of `Section2SepHolderPatch` / `section2_sep_holder_mx_inputs`. The Robin flux of the
inclusion `i` is `q = -γᵢ⁻¹ (T₊u₊ - T₋u₋)` with `γᵢ ≥ γ₀` on `∂Dᵢ`, so `|q| ≤ (2/γ₀)‖φ‖∞` (by the `L∞` bound, taken
as hypothesis `s8_linf_statement`). The patch constant is chosen before the Robin data and does not depend on
`γ₀`, `Λ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- A sum over `Fin 2` with one nonzero term. -/
theorem section8_sep0_sum_single (J : Fin 2 → ℝ) (i : Fin 2) (h : ∀ l, l ≠ i → J l = 0) :
    ∑ l : Fin 2, J l = J i :=
  Finset.sum_eq_single i (fun l _ hl => h l hl) (fun hi => absurd (Finset.mem_univ i) hi)

section RobinVariable

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : Fin 2 → 𝔼 n → ℝ} {hγ : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), 0 < γ i x}
  {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- The inputs of the boundary patch at the inclusion `i` for a variable Robin solution (as `section2_sep_holder_mx_inputs`). -/
theorem section8_sep0_mx_inputs
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hlinf : eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞ (volume.restrict
      ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))) ∧
      eLpNorm (u.val.snd.fst : 𝔼 n → ℝ) ∞ (volume.restrict
        ((D 0 : Set (𝔼 n)) ∪ D 1)) ≤
      eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))))
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγc : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (𝔼 n))))
    (i : Fin 2) (z : 𝔼 n) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (hball : Metric.ball z ρ ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z ρ) (closure (D l : Set (𝔼 n))))
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (Di : Set (𝔼 n)) (hDi : (D i : Set (𝔼 n)) = Di) :
    let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
    let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace (D 0 ⊔ D 1)) := ⟨u.val.snd, u.property.2⟩
    let q : 𝔼 n → ℝ := fun x => -(γ i x)⁻¹ * (boundary_trace n hn U g.1.1 g.1.2 up x -
      boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x)
    let σD := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier Di ∩ Metric.ball z ρ)
    let Φ := (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))).toReal
    AEStronglyMeasurable q σD ∧ (∀ᵐ x ∂σD, |q x| ≤ 2 / γ₀ * Φ) ∧
    ∀ v : ↥(Sobolev.h1_subspace U),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((U : Set (𝔼 n)) \ Metric.closedBall z ρ')] 0 →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set (𝔼 n))) =
        ∫ x, q x * (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) x ∂σD := by
  subst hDi
  intro g U up um q σD Φ
  have hMeas := section2_boundary_measure_le n Ω D hΩb hΩL hDL hDin hclear hgap
  have hσD : σD ≤ (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n))) := Measure.restrict_mono Set.inter_subset_left le_rfl
  have hDU := hσD.trans (hMeas.2 i).1
  have hDV := hσD.trans (hMeas.2 i).2
  have hmeasS : MeasurableSet (frontier (D i : Set (𝔼 n))) := isClosed_frontier.measurableSet
  have hmemσ : ∀ᵐ x ∂σD, x ∈ frontier (D i : Set (𝔼 n)) := by
    have : ∀ᵐ x ∂σD, x ∈ frontier (D i : Set (𝔼 n)) ∩ Metric.ball z ρ :=
      ae_restrict_mem (isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet)
    filter_upwards [this] with x hx using hx.1
  refine ⟨?_, ?_, ?_⟩
  · have hp : AEStronglyMeasurable (boundary_trace n hn U g.1.1 g.1.2 up : 𝔼 n → ℝ) σD :=
      (Lp.aestronglyMeasurable _).mono_measure hDU
    have hm : AEStronglyMeasurable
        (boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um : 𝔼 n → ℝ) σD :=
      (Lp.aestronglyMeasurable _).mono_measure hDV
    have hinv : ContinuousOn (fun x => -(γ i x)⁻¹) (frontier (D i : Set (𝔼 n))) :=
      ((hγc i).inv₀ fun x hx => (hγ i x hx).ne').neg
    have hq : AEStronglyMeasurable (fun x => -(γ i x)⁻¹)
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D i : Set (𝔼 n)))) := hinv.aestronglyMeasurable hmeasS
    exact (hq.mono_measure hσD).mul (hp.sub hm)
  · have hTp := section2_trace_linf_contraction n hn U g.1.1 g.1.2 up
    have hTm := section2_trace_linf_contraction n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um
    have hφ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := (ENNReal.ofReal_toReal hfin).symm
    have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
    have hp : eLpNorm (boundary_trace n hn U g.1.1 g.1.2 up : 𝔼 n → ℝ) ∞ σD ≤ ENNReal.ofReal Φ :=
      (eLpNorm_mono_measure _ hDU).trans (hTp.trans (hlinf.1.trans hφ.le))
    have hm : eLpNorm (boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um : 𝔼 n → ℝ) ∞ σD ≤
        ENNReal.ofReal Φ :=
      (eLpNorm_mono_measure _ hDV).trans (hTm.trans (hlinf.2.trans hφ.le))
    filter_upwards [section2_sep_holder_ae_abs_le hΦ hp, section2_sep_holder_ae_abs_le hΦ hm,
      hmemσ] with x hx1 hx2 hx3
    have h1 := section2_sep_holder_abs_flux (hγ i x hx3) hx1 hx2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    exact div_le_div_of_nonneg_left (by norm_num) hγ₀ (hγb i x hx3)
  · intro v hv
    have hfΩ := section2_frontier_outer_subset n Ω D hΩb hΩL hDL hDin hclear hgap
    have hfD := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap
    have tz := GT836Bundle.rl_trace_ae_zero hn U g.1.1 g.1.2 z ρ ρ' hρ v hv
    have hmono : ∀ S : Set (𝔼 n), S ⊆ (Metric.ball z ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) →
        ((boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure
          (n - 1) : Measure (𝔼 n)).restrict S] 0) := fun S hS =>
      tz.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
    have hΩtz : (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure
        (n - 1) : Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))] (fun _ => (0 : ℝ)) :=
      hmono _ fun x hx => ⟨GT836Bundle.rl_frontier_off_ball Ω z ρ hball hx, hfΩ hx⟩
    have hDtz : ∀ l : Fin 2, l ≠ i → (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D l : Set (𝔼 n)))] (fun _ => (0 : ℝ)) := fun l hl =>
      hmono _ fun x hx => ⟨fun hxb => Set.disjoint_left.mp (hdisj l hl) hxb
        (frontier_subset_closure hx), hfD l hx⟩
    have h2 := (show _ ∧ _ ∧ _ from hsol).2.1 v hΩtz
    have hz : ∀ l : Fin 2, l ≠ i → (∫ x, (γ l x)⁻¹ *
        ((boundary_trace n hn U g.1.1 g.1.2 up x - boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x) *
          boundary_trace n hn U g.1.1 g.1.2 v x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D l : Set (𝔼 n)))) = 0 := by
      intro l hl
      apply integral_eq_zero_of_ae
      filter_upwards [hDtz l hl] with x hx
      simp only [hx, mul_zero, Pi.zero_apply]
    have hsum : (∑ l : Fin 2, ∫ x, (γ l x)⁻¹ *
        ((boundary_trace n hn U g.1.1 g.1.2 up x - boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x) *
          boundary_trace n hn U g.1.1 g.1.2 v x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D l : Set (𝔼 n)))) =
        ∫ x, (γ i x)⁻¹ *
        ((boundary_trace n hn U g.1.1 g.1.2 up x - boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x) *
          boundary_trace n hn U g.1.1 g.1.2 v x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D i : Set (𝔼 n))) := by
      exact section8_sep0_sum_single (fun l => ∫ x, (γ l x)⁻¹ *
        ((boundary_trace n hn U g.1.1 g.1.2 up x - boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x) *
          boundary_trace n hn U g.1.1 g.1.2 v x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D l : Set (𝔼 n)))) i hz
    rw [hsum] at h2
    have hneg : (∫ x, q x * (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D i : Set (𝔼 n)))) =
        -∫ x, (γ i x)⁻¹ *
        ((boundary_trace n hn U g.1.1 g.1.2 up x - boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x) *
          boundary_trace n hn U g.1.1 g.1.2 v x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
          (frontier (D i : Set (𝔼 n))) := by
      rw [← integral_neg]
      congr 1
      ext x
      simp only [q]
      ring
    have hsub : (Metric.ball z ρ)ᶜ ∩ frontier (D i : Set (𝔼 n)) ⊆
        (Metric.ball z ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) :=
      Set.inter_subset_inter_right _ (hfD i)
    have hres := section2_sep_holder_integral_restrict
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)) (frontier (D i : Set (𝔼 n)))
      (Metric.ball z ρ) Metric.isOpen_ball.measurableSet q
      (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ)
      (ae_restrict_of_ae_restrict_of_subset hsub tz)
    change _ = ∫ x, q x * (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (D i : Set (𝔼 n)) ∩ Metric.ball z ρ)
    rw [← hres, hneg]
    linarith

end RobinVariable

/-- The boundary-patch property at radius `t` with constant `C` for the reference shape `B`, for variable
`γ` with `γ₀ ≤ γᵢ` on `∂Dᵢ` and `γᵢ` continuous there (the part of the patch theorem after its constants;
`C` does not depend on `γ₀`). -/
@[expose] def section8Sep0PatchProp (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (B : 𝒪 n) (t C : ℝ) : Prop :=
  s8_linf_statement →
  ∀ (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n)
    (hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))) (hΩL : Geometry.has_lipschitz_boundary Ω)
    (hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)) (hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω)
    (hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (γ : Fin 2 → 𝔼 n → ℝ) (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), 0 < γ i x)
    (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγc : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (𝔼 n))))
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
  Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u →
  IsConnected (Ω : Set (𝔼 n)) → (∀ i, IsConnected (D i : Set (𝔼 n))) →
  eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n)))) ≠ ⊤ →
  ∀ (i : Fin 2) (c z : 𝔼 n), (D i : Set (𝔼 n)) = (fun x => x + c) '' (B : Set (𝔼 n)) →
  z ∈ frontier (D i : Set (𝔼 n)) → Metric.ball z (4 * t) ⊆ (Ω : Set (𝔼 n)) →
  (∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z (4 * t)) (closure (D l : Set (𝔼 n)))) →
  ∃ v : 𝔼 n → ℝ,
    v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball z t)] (u.val.fst.fst : 𝔼 n → ℝ) ∧
    ContinuousOn v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) ∧
    Section3.section3SupNorm
        (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) v +
      Section3.section3HolderSeminorm β
        (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball z t) v ≤
      ENNReal.ofReal (C * ((eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal +
        2 / γ₀ * (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal))

end PaperFormalization.Internal

end
