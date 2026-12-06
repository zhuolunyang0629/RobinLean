module

public import PaperFormalization.Internal.Section7LinearNodeStatements
public import PaperFormalization.Internal.Section2PhaseFacts
public import PaperFormalization.Internal.Section2MaximumPrincipleEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Section 7, Lemma 7.3, uniqueness of the Robin solution

For two solutions with a.e. equal data the difference `d` has zero outer trace and satisfies both weak
clauses with zero data; testing with `d` itself gives zero energy (`section2_energy_vanishing`), and
`section2_piecewise_rigidity` gives `d = 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- A continuous linear map into `L²` sends differences to a.e. differences. -/
theorem section7_linear_clm_sub_ae {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} (T : X →L[ℝ] Lp ℝ 2 ν) (x y : X) :
    (T (x - y) : α → ℝ) =ᵐ[ν] fun a => T x a - T y a :=
  (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => (z : α → ℝ)) (map_sub T x y))).trans
    (Lp.coeFn_sub _ _)

/-- `f = g` a.e. when the a.e. difference `d = f - g` vanishes a.e. -/
theorem section7_linear_ae_eq_of_sub {α β : Type*} [MeasurableSpace α] [AddGroup β] {μ : Measure α}
    {f g d : α → β} (hd : d =ᵐ[μ] fun x => f x - g x) (h0 : d =ᵐ[μ] 0) : f =ᵐ[μ] g := by
  filter_upwards [hd, h0] with x h1 h2
  rw [h2] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- Exterior weak clause for a difference of two solutions. -/
theorem section7_linear_clause_ext_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure α) (ν : Fin 2 → Measure α) (γ : ℝ)
    (Gu Gw Gd Gv : α → E) (au bu aw bw ad bd t : α → ℝ)
    (e1 : (∫ x, inner ℝ (Gu x) (Gv x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * t x ∂ν i = 0)
    (e2 : (∫ x, inner ℝ (Gw x) (Gv x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * t x ∂ν i = 0)
    (hGd : Gd =ᵐ[μ] fun x => Gu x - Gw x)
    (had : ∀ i, ad =ᵐ[ν i] fun x => au x - aw x) (hbd : ∀ i, bd =ᵐ[ν i] fun x => bu x - bw x)
    (i1 : Integrable (fun x => inner ℝ (Gu x) (Gv x)) μ)
    (i2 : Integrable (fun x => inner ℝ (Gw x) (Gv x)) μ)
    (i3 : ∀ i, Integrable (fun x => (au x - bu x) * t x) (ν i))
    (i4 : ∀ i, Integrable (fun x => (aw x - bw x) * t x) (ν i)) :
    (∫ x, inner ℝ (Gd x) (Gv x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (ad x - bd x) * t x ∂ν i = 0 := by
  have hA : (∫ x, inner ℝ (Gd x) (Gv x) ∂μ) =
      (∫ x, inner ℝ (Gu x) (Gv x) ∂μ) - ∫ x, inner ℝ (Gw x) (Gv x) ∂μ := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hGd] with x hx
    rw [hx, inner_sub_left]
  have hB : ∀ i, ∫ x, (ad x - bd x) * t x ∂ν i =
      (∫ x, (au x - bu x) * t x ∂ν i) - ∫ x, (aw x - bw x) * t x ∂ν i := fun i => by
    rw [← integral_sub (i3 i) (i4 i)]
    refine integral_congr_ae ?_
    filter_upwards [had i, hbd i] with x h1 h2
    rw [h1, h2]
    ring
  simp only [Fin.sum_univ_two] at e1 e2 ⊢
  rw [hA, hB 0, hB 1]
  linarith

/-- Interior weak clause for a difference of two solutions. -/
theorem section7_linear_clause_int_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ ν : Fin 2 → Measure α) (γ : ℝ) (k : Fin 2 → ℝ)
    (Hu Hw Hd Hv : α → E) (au bu aw bw ad bd t : α → ℝ)
    (e1 : (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hu x) (Hv x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * t x ∂ν i = 0)
    (e2 : (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hw x) (Hv x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * t x ∂ν i = 0)
    (hHd : ∀ i, Hd =ᵐ[μ i] fun x => Hu x - Hw x)
    (had : ∀ i, ad =ᵐ[ν i] fun x => au x - aw x) (hbd : ∀ i, bd =ᵐ[ν i] fun x => bu x - bw x)
    (i1 : ∀ i, Integrable (fun x => k i * inner ℝ (Hu x) (Hv x)) (μ i))
    (i2 : ∀ i, Integrable (fun x => k i * inner ℝ (Hw x) (Hv x)) (μ i))
    (i3 : ∀ i, Integrable (fun x => (au x - bu x) * t x) (ν i))
    (i4 : ∀ i, Integrable (fun x => (aw x - bw x) * t x) (ν i)) :
    (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hd x) (Hv x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (ad x - bd x) * t x ∂ν i = 0 := by
  have hA : ∀ i, (∫ x, k i * inner ℝ (Hd x) (Hv x) ∂μ i) =
      (∫ x, k i * inner ℝ (Hu x) (Hv x) ∂μ i) - ∫ x, k i * inner ℝ (Hw x) (Hv x) ∂μ i := fun i => by
    rw [← integral_sub (i1 i) (i2 i)]
    refine integral_congr_ae ?_
    filter_upwards [hHd i] with x hx
    rw [hx, inner_sub_left]
    ring
  have hB : ∀ i, ∫ x, (ad x - bd x) * t x ∂ν i =
      (∫ x, (au x - bu x) * t x ∂ν i) - ∫ x, (aw x - bw x) * t x ∂ν i := fun i => by
    rw [← integral_sub (i3 i) (i4 i)]
    refine integral_congr_ae ?_
    filter_upwards [had i, hbd i] with x h1 h2
    rw [h1, h2]
    ring
  simp only [Fin.sum_univ_two] at e1 e2 ⊢
  rw [hA 0, hA 1, hB 0, hB 1]
  linarith

/-- Two piecewise elements with a.e. equal components coincide. -/
theorem section7_linear_piecewise_ext {n : ℕ}
    {Ω D₀ D₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (u w : ↥(Sobolev.piecewise_h1_subspace Ω D₀ D₁))
    (h1 : u.val.fst.fst = w.val.fst.fst) (h2 : u.val.fst.snd = w.val.fst.snd)
    (h3 : u.val.snd.fst = w.val.snd.fst) (h4 : u.val.snd.snd = w.val.snd.snd) : u = w := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext ((WithLp.ofLp_injective 2) (Prod.ext h1 h2))
    ((WithLp.ofLp_injective 2) (Prod.ext h3 h4))

/-- Uniqueness of the Robin solution for a.e. equal data. -/
theorem section7_linear_uniqueness : section7_linear_uniqueness_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩc hDc γ hγ k hk
    SΩ φ ψ hφψ u w hu hw
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let d := u - w
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let wp : ↥(Sobolev.h1_subspace U) := ⟨w.val.fst, w.property.1⟩
  let wm : ↥(Sobolev.h1_subspace V) := ⟨w.val.snd, w.property.2⟩
  let dp : ↥(Sobolev.h1_subspace U) := ⟨d.val.fst, d.property.1⟩
  let dm : ↥(Sobolev.h1_subspace V) := ⟨d.val.snd, d.property.2⟩
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hTp : (Tplus dp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ U]
      fun x => Tplus up x - Tplus wp x := section7_linear_clm_sub_ae Tplus up wp
  have hTm : (Tminus dm : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ V]
      fun x => Tminus um x - Tminus wm x := section7_linear_clm_sub_ae Tminus um wm
  have htrans := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hTpD := ((htrans _ _).1 hTp).2
  have hTmD := (htrans _ _).2 hTm
  have hΩ0 : (Tplus dp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω]
      (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
    filter_upwards [((htrans _ _).1 hTp).1, hu1, hw1, hφψ] with x h1 h2 h3 h4
    rw [h1]
    change Tplus up x - Tplus wp x = 0
    rw [show (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) x = φ x from h2,
      show (Tplus wp : EuclideanSpace ℝ (Fin n) → ℝ) x = ψ x from h3, h4, sub_self]
  have hgp : (d.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => u.val.fst.snd x - w.val.fst.snd x := Lp.coeFn_sub _ _
  have hgm : (d.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => u.val.snd.snd x - w.val.snd.snd x := Lp.coeFn_sub _ _
  have hint := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap k
  have hsubD : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i x hx => by
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
  have c2 := section7_linear_clause_ext_sub (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => σ (D i)) γ _ _ _ _ _ _ _ _ _ _ _ (hu2 dp hΩ0) (hw2 dp hΩ0) hgp hTpD hTmD
    (hint u dp dm 0).2.2.2.1 (hint w dp dm 0).2.2.2.1 (fun i => (hint u dp dm i).2.2.2.2.1)
    (fun i => (hint w dp dm i).2.2.2.2.1)
  have c3 := section7_linear_clause_int_sub
    (fun i => volume.restrict ((D i : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))) (fun i => σ (D i)) γ k _ _ _ _ _ _ _ _ _ _ _ (hu3 dm) (hw3 dm)
    (fun i => ae_restrict_of_ae_restrict_of_subset (hsubD i) hgm) hTpD hTmD
    (fun i => (hint u dp dm i).2.2.2.2.2.1) (fun i => (hint w dp dm i).2.2.2.2.2.1)
    (fun i => (hint u dp dm i).2.2.2.2.2.2) (fun i => (hint w dp dm i).2.2.2.2.2.2)
  have key := section2_energy_vanishing (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => volume.restrict ((D i : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))))
    (fun i => σ (D i)) γ hγ k hk
    (d.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dp.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dm.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Tplus dp : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus dm : EuclideanSpace ℝ (Fin n) → ℝ)
    (Tplus dp : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus dm : EuclideanSpace ℝ (Fin n) → ℝ)
    (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
    (fun i => Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
    (fun i => Eventually.of_forall fun x => le_of_eq (sq _))
    (hint d dp dm 0).2.2.2.1 (fun i => (hint d dp dm i).2.2.2.2.2.1)
    (fun i => (hint d dp dm i).2.2.2.2.1) (fun i => (hint d dp dm i).2.2.2.2.2.2)
    c2.le c3.le
  obtain ⟨kU, kV, kJ⟩ := key
  have hV0 : (d.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
    (ae_restrict_union_iff (D 0 : Set (EuclideanSpace ℝ (Fin n)))
      (D 1 : Set (EuclideanSpace ℝ (Fin n))) (fun x => d.val.snd.snd x = 0)).mpr ⟨kV 0, kV 1⟩
  have hrig := section2_piecewise_rigidity n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap hΩc hDc d kU hV0 kJ hΩ0
  exact section7_linear_piecewise_ext u w
    (Lp.ext (section7_linear_ae_eq_of_sub (Lp.coeFn_sub _ _) hrig.1))
    (Lp.ext (section7_linear_ae_eq_of_sub hgp kU))
    (Lp.ext (section7_linear_ae_eq_of_sub (Lp.coeFn_sub _ _) hrig.2))
    (Lp.ext (section7_linear_ae_eq_of_sub hgm hV0))

end PaperFormalization.Internal

end
