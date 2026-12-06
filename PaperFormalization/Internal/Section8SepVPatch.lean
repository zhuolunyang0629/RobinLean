module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.Section8SepVFlux
import PaperFormalization.Internal.Section8SepVAux
import PaperFormalization.Internal.Section8Sep0Harmonic
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2RegMorreyClosure
import PaperFormalization.Internal.Section2RegSupNorms
import PaperFormalization.Internal.Section2LinfBound
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.NormCharacterization
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Separation.Hausdorff

/-! # Separated estimate, variable `γ`: flux data at a boundary point

The separated-estimate Hölder representative of `u₊` on `U ∩ B(a, R)` is extended to the closure
(`section2_morrey_closure_extension`), the inclusion-estimate representative of `u₋` is Hölder on `cl Dᵢ`;
together they give a representative of the Robin flux `-γᵢ(x)⁻¹(T₊u₊ - T₋u₋)` continuous on
`∂U ∩ B(a, ρ)`, with explicit sup and seminorm bounds, satisfying the conormal identity. The flux `-γᵢ(x)⁻¹(v₊ - v₋)`
has sup `≤ γ₀⁻¹(A + Φ)` and, by the product rule with the `Λ`-Lipschitz `γᵢ` on the ball of radius `ρ`, seminorm
`≤ γ₀⁻¹(A + B₀) + h (A + Φ)` with `h ≥ max Λ 0 γ₀⁻² (2ρ)^{1-β}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section Robin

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

/-- Flux data at a boundary point `a ∈ ∂Dᵢ`: from a Hölder patch representative of the plus phase
on `U ∩ B(a, R)` (separated Hölder estimate) and a Hölder representative of the minus phase continuous on `cl Dᵢ`
(inclusion Hölder estimate), the conormal flux `q = -γ⁻¹(T₊u₊ - T₋u₋)` has a representative continuous on
`∂U ∩ B(a, ρ)` with explicit sup and `β`-seminorm bounds, for which the conormal identity holds. -/
theorem section8_sepv_patch_data
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hT1 : section2SepRegLocalTraceProp) (hLINF : s8_linf_statement) (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀) (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγL : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), ∀ y ∈ frontier (D i : Set (𝔼 n)),
      |γ i x - γ i y| ≤ Λ * dist x y)
    (h : ℝ) (i : Fin 2) (a : 𝔼 n) (R ρ : ℝ) (hρ0 : 0 < ρ)
    (hh : max Λ 0 * γ₀⁻¹ ^ 2 * (2 * ρ) ^ (1 - (β : ℝ)) ≤ h) (hρR : ρ < R)
    (hball : Metric.ball a R ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball a R) (closure (D l : Set (𝔼 n))))
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ)
    (A B₀ : ℝ) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (v₀ : 𝔼 n → ℝ)
    (hv₀ae : v₀ =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R)] (u.val.fst.fst : 𝔼 n → ℝ))
    (hv₀H : section3HolderNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R) v₀ ≤ ENNReal.ofReal A)
    (vm : 𝔼 n → ℝ)
    (hvmae : vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ))
    (hvmc : ContinuousOn vm (closure (D i : Set (𝔼 n))))
    (hvmH : section3HolderSeminorm β (D i : Set (𝔼 n)) vm ≤ ENNReal.ofReal B₀) :
    ∃ q : 𝔼 n → ℝ,
      ContinuousOn q (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a ρ) ∧
      section3SupNorm (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
          Metric.ball a ρ) q +
        section3HolderSeminorm β (frontier ((Ω : Set (𝔼 n)) \
          closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a ρ) q ≤
          ENNReal.ofReal (γ₀⁻¹ * (A + Φ) + (γ₀⁻¹ * (A + B₀) + h * (A + Φ))) ∧
      ∀ ψ : 𝔼 n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball a ρ →
        (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
            ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) =
          ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) := by
  classical
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  have hγi : 0 < γ₀⁻¹ := inv_pos.2 hγ₀
  have hγc : ∀ j, ContinuousOn (γ j) (frontier (D j : Set (𝔼 n))) := fun j =>
    section8_sep0_continuousOn _ (γ j) Λ (hγL j)
  have hh0 : 0 ≤ h := le_trans (by positivity) hh
  have hDsub : (D i : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    (Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩ :
      ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1) i
  -- plus side: Hölder extension of the separated-estimate representative to the closure of the patch
  have hv₀semi : section3HolderSeminorm β (((Ω : Set (𝔼 n)) \
      closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R) v₀ < ⊤ :=
    (le_add_self.trans hv₀H).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨w, hweq, hwc, hwsemi, hwsup⟩ := section2_morrey_closure_extension n β hβ _ v₀ hv₀semi
  have hwb := section2_sep_holder_extract β (closure (((Ω : Set (𝔼 n)) \
      closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R)) w A hA
    (by rw [hwsemi, hwsup]; exact hv₀H)
  -- minus side: sup and closure Hölder bound of the inclusion-estimate representative
  have hlinf := hLINF n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  have hvmsup : section3SupNorm (closure (D i : Set (𝔼 n))) vm ≤ ENNReal.ofReal Φ := by
    rw [section2_continuous_representative_sup n (D i) (u.val.snd.fst : 𝔼 n → ℝ) vm hvmc
      (ae_restrict_of_ae_restrict_of_subset hDsub hvmae)
      ((Lp.aestronglyMeasurable u.val.snd.fst).mono_measure
        (Measure.restrict_mono hDsub le_rfl))]
    exact ((eLpNorm_mono_measure _ (Measure.restrict_mono hDsub le_rfl)).trans hlinf.2).trans
      hΦ.le
  have hvmsup' := (section3SupNorm_le_iff (closure (D i : Set (𝔼 n))) vm Φ hΦ0).1 hvmsup
  obtain ⟨w', hw'eq, hw'c, hw'semi, -⟩ := section2_morrey_closure_extension n β hβ
    (D i : Set (𝔼 n)) vm (hvmH.trans_lt ENNReal.ofReal_lt_top)
  have hvw : Set.EqOn vm w' (closure (D i : Set (𝔼 n))) :=
    Set.EqOn.of_subset_closure hw'eq.symm hvmc hw'c subset_closure le_rfl
  have hw'H := section2_sep_reg_semi_extract β (closure (D i : Set (𝔼 n))) w' B₀ hB₀
    (hw'semi.trans_le hvmH)
  have hvmH' : ∀ x ∈ closure (D i : Set (𝔼 n)), ∀ y ∈ closure (D i : Set (𝔼 n)),
      |vm x - vm y| ≤ B₀ * dist x y ^ (β : ℝ) := by
    intro x hx y hy
    rw [hvw hx, hvw hy]
    exact hw'H x hx y hy
  -- the representative of the plus trace near `a`
  let vp : 𝔼 n → ℝ := fun x =>
    if x ∈ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1) ∧ x ∉ Metric.ball a R then
      (u.val.fst.fst : 𝔼 n → ℝ) x else w x
  have hvpw : ∀ x ∈ Metric.ball a R, vp x = w x := fun x hx => ite_eq_right fun h => h.2 hx
  have hclS : closure ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R ⊆
      closure (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R) := by
    rintro x ⟨hx1, hx2⟩
    have h : x ∈ closure (Metric.ball a R ∩
        ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) :=
      Metric.isOpen_ball.inter_closure ⟨hx2, hx1⟩
    rwa [Set.inter_comm] at h
  have hvpc : ContinuousOn vp (closure ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R) := (hwc.mono hclS).congr fun x hx => hvpw x hx.2
  have hvpae : vp =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ) := by
    have h0 : ∀ᵐ x ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)),
        x ∈ Metric.ball a R → v₀ x = (u.val.fst.fst : 𝔼 n → ℝ) x := by
      refine (ae_restrict_iff' measurableSet_ball).1 ?_
      rw [Measure.restrict_restrict measurableSet_ball, Set.inter_comm]
      exact hv₀ae
    filter_upwards [h0, ae_restrict_mem hUo.measurableSet] with x hx hxU
    by_cases hxb : x ∈ Metric.ball a R
    · rw [hvpw x hxb, hweq ⟨hxU, hxb⟩]
      exact hx hxb
    · exact ite_eq_left ⟨hxU, hxb⟩
  -- the boundary portion inside `B(a, ρ)`
  have hballρ : Metric.ball a ρ ⊆ (Ω : Set (𝔼 n)) :=
    (Metric.ball_subset_ball hρR.le).trans hball
  have hdisjρ : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball a ρ) (closure (D l : Set (𝔼 n))) :=
    fun l hl => (hdisj l hl).mono_left (Metric.ball_subset_ball hρR.le)
  have hfr := section2_sep_reg_frontier_ball Ω D i
    (section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap i)
    (section2_frontier_outer_phase_subset n Ω D hΩb hΩL hDL hDin hclear hgap)
    (Metric.ball a ρ) hballρ hdisjρ
  have hG : ∀ x ∈ frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a ρ,
      x ∈ closure (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R) ∧
      x ∈ closure (D i : Set (𝔼 n)) ∧ vp x = w x ∧ x ∈ frontier (D i : Set (𝔼 n)) := by
    intro x hx
    have hxR : x ∈ Metric.ball a R := Metric.ball_subset_ball hρR.le hx.2
    refine ⟨hclS ⟨frontier_subset_closure hx.1, hxR⟩, ?_, hvpw x hxR, ?_⟩
    · rw [hfr] at hx
      exact frontier_subset_closure hx.1
    · rw [hfr] at hx
      exact hx.1
  have hsubfr : frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a ρ ⊆
      frontier (D i : Set (𝔼 n)) := fun x hx => (hG x hx).2.2.2
  refine ⟨fun x => -(γ i x)⁻¹ * (vp x - vm x), ?_, ?_, ?_⟩
  · have hG1 : frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a ρ ⊆
        closure ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a R :=
      fun x hx => ⟨frontier_subset_closure hx.1, Metric.ball_subset_ball hρR.le hx.2⟩
    have hinv : ContinuousOn (fun x => -(γ i x)⁻¹) (frontier ((Ω : Set (𝔼 n)) \
        closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩ Metric.ball a ρ) :=
      (((hγc i).mono hsubfr).inv₀ fun x hx => (hγ i x (hsubfr hx)).ne').neg
    exact hinv.mul ((hvpc.mono hG1).sub (hvmc.mono fun x hx => (hG x hx).2.1))
  · have hM0 : 0 ≤ γ₀⁻¹ * (A + B₀) + h * (A + Φ) :=
      add_nonneg (mul_nonneg hγi.le (add_nonneg hA hB₀)) (mul_nonneg hh0 (add_nonneg hA hΦ0))
    rw [ENNReal.ofReal_add (mul_nonneg hγi.le (add_nonneg hA hΦ0)) hM0]
    refine add_le_add ?_ ?_
    · refine (section3SupNorm_le_iff _ _ _ (mul_nonneg hγi.le (add_nonneg hA hΦ0))).2 ?_
      intro x hx
      obtain ⟨hxS, hxD, hxw, hxF⟩ := hG x hx
      show ‖-(γ i x)⁻¹ * (vp x - vm x)‖ ≤ _
      rw [Real.norm_eq_abs, hxw]
      have hm : |vm x| ≤ Φ := by simpa [Real.norm_eq_abs] using hvmsup' x hxD
      exact section8_sepv_q_abs hγ₀ (hγb i x hxF) (hwb.1 x hxS) hm
    · refine section2_sep_holder_seminorm_le β _ _ _ hM0 ?_
      intro x hx y hy
      obtain ⟨hxS, hxD, hxw, hxF⟩ := hG x hx
      obtain ⟨hyS, hyD, hyw, hyF⟩ := hG y hy
      show |-(γ i x)⁻¹ * (vp x - vm x) - -(γ i y)⁻¹ * (vp y - vm y)| ≤ _
      rw [hxw, hyw]
      have hm : |vm y| ≤ Φ := by simpa [Real.norm_eq_abs] using hvmsup' y hyD
      have hcd : |w y - vm y| ≤ A + Φ := (abs_sub _ _).trans (add_le_add (hwb.1 y hyS) hm)
      have hxy : dist x y ≤ 2 * ρ := by
        have h1 := dist_triangle x a y
        have h2 : dist x a < ρ := hx.2
        have h3 : dist a y < ρ := by rw [dist_comm]; exact hy.2
        linarith
      have hΛ : |γ i x - γ i y| ≤ max Λ 0 * dist x y :=
        (hγL i x hxF y hyF).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      have het := section8_sepv_dist_le dist_nonneg hxy hβ1.le
      have hq := section8_sepv_q_holder hγ₀ (hγb i x hxF) (hγb i y hyF) (le_max_right Λ 0) hΛ
        dist_nonneg het (hwb.2 x hxS y hyS) (hvmH' x hxD y hyD) hcd
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (add_nonneg hA hΦ0))
  · intro ψ hψ hψc hψs
    exact section8_sepv_flux hsol hΩc hDc (by rw [hΦ]; exact ENNReal.ofReal_ne_top) hT1 hLINF γ₀ Λ
      hγ₀ hγb hγL i a R ρ hρR hball hdisj vp vm hvpc hvpae hvmc hvmae ψ hψ hψc hψs

end Robin

end PaperFormalization.Internal

end
