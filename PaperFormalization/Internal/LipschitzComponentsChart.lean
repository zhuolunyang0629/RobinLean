module

public import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Connected patches for Lipschitz epigraph charts

A smaller strict epigraph in a Lipschitz boundary chart is connected and open,
contains a relative neighborhood of its boundary point, and lies in the domain.
-/

set_option autoImplicit false

public section

open Set
open scoped NNReal

namespace PaperFormalization.Internal

theorem exists_connected_lipschitz_chart
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ))
    {r : ℝ} (hr : 0 < r) {K : ℝ≥0} {φ : X → ℝ}
    (hφ0 : φ 0 = 0) (hφ : LipschitzOnWith K φ (Metric.ball 0 r))
    {Ω : Set E}
    (hΩ : ∀ (y : X) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω ↔ φ y < t)) :
    ∃ W : Set E, ∃ δ : ℝ, IsOpen W ∧ IsConnected W ∧ W ⊆ Ω ∧
      0 < δ ∧ ∀ z ∈ Ω, z ∈ Metric.ball x δ → z ∈ W := by
  let R : ℝ := r / (4 * ((K : ℝ) + 1))
  have hK : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  have hR : 0 < R := by dsimp [R]; positivity
  have hRlt : R < r := by
    dsimp [R]
    have hden : 1 < 4 * ((K : ℝ) + 1) := by nlinarith [K.coe_nonneg]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hr])
  have hRhalf : R < r / 2 := by
    dsimp [R]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [K.coe_nonneg, hr]
  have hKbound : (K : ℝ) * R ≤ r / 4 := by
    dsimp [R]
    rw [div_eq_mul_inv]
    have hmul : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith [K.coe_nonneg]
    have hpos : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hdenpos : 0 < (K : ℝ) + 1 := hK
    calc
      (K : ℝ) * (r / (4 * ((K : ℝ) + 1))) = r * ((K : ℝ) / (4 * ((K : ℝ) + 1))) := by ring
      _ ≤ r * (1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hpos]
      _ = r / 4 := by ring
  have hsmall (y : X) (hy : ‖y‖ < R) : |φ y| ≤ (K : ℝ) * ‖y‖ := by
    have hsub : y ∈ Metric.ball 0 r := by
      exact mem_ball_zero_iff.mpr (hy.trans hRlt)
    simpa only [hφ0, dist_zero_right, Real.norm_eq_abs] using
      hφ.dist_le_mul y hsub 0 (Metric.mem_ball_self hr)
  let B : Set X := Metric.ball 0 R
  let F (y : {y : X // y ∈ B}) : Set (X × ℝ) :=
    (fun t : ℝ => (y.1, t)) '' Set.Ioo (φ y.1) (r / 2)
  let base : Set (X × ℝ) := (fun y : X => (y, r / 3)) '' B
  let D : Set (X × ℝ) := {p | p.1 ∈ B ∧ φ p.1 < p.2 ∧ p.2 < r / 2}
  have hbase : IsPreconnected base := by
    exact (convex_ball 0 R).isPreconnected.image _
      (continuous_id.prodMk continuous_const).continuousOn
  have hfib (y : {y : X // y ∈ B}) : IsPreconnected (F y) := by
    exact isPreconnected_Ioo.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hlevel (y : {y : X // y ∈ B}) : φ y.1 < r / 3 := by
    have hh := hsmall y.1 (mem_ball_zero_iff.mp y.2)
    have hmul : (K : ℝ) * ‖y.1‖ ≤ (K : ℝ) * R :=
      mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp y.2).le K.coe_nonneg
    have habs : |φ y.1| ≤ r / 4 := hh.trans (hmul.trans hKbound)
    have hφupper := (abs_le.mp habs).2
    linarith [hφupper, hr]
  have hD_eq : D = ⋃ y : {y : X // y ∈ B}, F y := by
    ext p
    constructor
    · rintro ⟨hpB, hlow, hup⟩
      refine Set.mem_iUnion.mpr ⟨⟨p.1, hpB⟩, ?_⟩
      exact (Set.mem_image (fun t : ℝ => (p.1, t)) (Set.Ioo (φ p.1) (r / 2)) p).2
        ⟨p.2, ⟨hlow, hup⟩, by cases p; rfl⟩
    · simp only [Set.mem_iUnion]
      rintro ⟨y, hp⟩
      obtain ⟨t, ht, hp⟩ := (Set.mem_image _ _ _).1 hp
      cases hp
      exact ⟨y.2, ht.1, ht.2⟩
  have hS (y : {y : X // y ∈ B}) : IsPreconnected (F y ∪ base) := by
    apply (hfib y).union'
    · refine ⟨(y.1, r / 3), ?_, ?_⟩
      · exact Set.mem_image_of_mem _ (by exact ⟨hlevel y, by linarith [hr]⟩)
      · exact Set.mem_image_of_mem _ y.2
    · exact hbase
  have hcommon : (⋂ y : {y : X // y ∈ B}, F y ∪ base).Nonempty := by
    refine ⟨(0, r / 3), Set.mem_iInter.mpr fun y => Or.inr ?_⟩
    exact Set.mem_image_of_mem _ (by simpa [B] using hR)
  have hDconn : IsPreconnected D := by
    rw [hD_eq]
    have hUn : (⋃ y : {y : X // y ∈ B}, F y ∪ base) = ⋃ y : {y : X // y ∈ B}, F y := by
      have hBsub : base ⊆ ⋃ y : {y : X // y ∈ B}, F y := by
        rintro p ⟨z, hz, rfl⟩
        refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
        exact Set.mem_image_of_mem _ (show r / 3 ∈ Set.Ioo (φ z) (r / 2) from
          ⟨hlevel ⟨z, hz⟩, by linarith [hr]⟩)
      ext p
      constructor
      · simp only [Set.mem_iUnion, Set.mem_union]
        rintro ⟨y, hp | hp⟩
        · exact ⟨y, hp⟩
        · simpa only [Set.mem_iUnion] using hBsub hp
      · simp only [Set.mem_iUnion, Set.mem_union]
        rintro ⟨y, hp⟩
        exact ⟨y, Or.inl hp⟩
    rw [← hUn]
    exact isPreconnected_iUnion hcommon hS
  have hDopen_sub : IsOpen {p : {y : X // y ∈ B} × ℝ | φ p.1.1 < p.2 ∧ p.2 < r / 2} := by
    have hcont : Continuous (fun p : {y : X // y ∈ B} × ℝ => φ p.1.1) :=
      (hφ.continuousOn.mono (by intro y hy; exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans hRlt))).domRestrict.comp continuous_fst
    exact (isOpen_lt hcont continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  let j : {y : X // y ∈ B} × ℝ → X × ℝ := fun p => (p.1.1, p.2)
  have hj : IsOpenMap j := Metric.isOpen_ball.isOpenMap_subtype_val.prodMap IsOpenMap.id
  have hDimage : j '' {p : {y : X // y ∈ B} × ℝ | φ p.1.1 < p.2 ∧ p.2 < r / 2} = D := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨q.1.2, hq1, hq2⟩
    · rintro ⟨hpB, hlow, hup⟩
      exact ⟨(⟨p.1, hpB⟩, p.2), ⟨hlow, hup⟩, by cases p; rfl⟩
  have hDopen : IsOpen D := by
    rw [← hDimage]
    exact hj _ hDopen_sub
  let H : X × ℝ ≃ₜ E :=
    ((WithLp.homeomorphProd 2 X ℝ).symm.trans Q.symm.toHomeomorph).trans
      (Homeomorph.addLeft x)
  let W : Set E := H '' D
  have hDcoordinates (p : X × ℝ) (hp : p ∈ D) :
      ‖p.1‖ < r ∧ |p.2| < r := by
    rcases hp with ⟨hyB, hlow, hup⟩
    have hyR : ‖p.1‖ < R := mem_ball_zero_iff.mp hyB
    have hybound := hsmall p.1 hyR
    have hmul : (K : ℝ) * ‖p.1‖ ≤ (K : ℝ) * R :=
      mul_le_mul_of_nonneg_left hyR.le K.coe_nonneg
    have habs : |φ p.1| ≤ r / 4 := hybound.trans (hmul.trans hKbound)
    have hphi := (abs_le.mp habs).1
    constructor
    · exact hyR.trans hRlt
    · have hphi' : -r / 4 ≤ φ p.1 := by linarith [hphi]
      have hlow' : -r / 4 < p.2 := lt_of_le_of_lt hphi' hlow
      have huppos : p.2 < r := by linarith [hup, hr]
      exact abs_lt.mpr ⟨by linarith [hr], huppos⟩
  have hWsub : W ⊆ Ω := by
    rintro z ⟨p, hpD, rfl⟩
    have hpcoords := hDcoordinates p hpD
    change (x + Q.symm (WithLp.toLp 2 (p.1, p.2))) ∈ Ω
    exact (hΩ p.1 p.2 hpcoords.1 hpcoords.2).2 hpD.2.1
  have hWopen : IsOpen W := by
    change IsOpen (H '' D)
    exact H.isOpenMap D hDopen
  have h00 : (0, r / 3) ∈ D := by
    simp [D, B, hφ0, hR, hr]; nlinarith [hr]
  have hWconn : IsConnected W := by
    refine ⟨?_, hDconn.image _ H.continuous.continuousOn⟩
    · refine ⟨H (0, r / 3), ?_⟩
      exact Set.mem_image_of_mem _ h00
  have hδ : 0 < R / 2 := by positivity
  refine ⟨W, R / 2, hWopen, hWconn, hWsub, hδ, ?_⟩
  intro z hzΩ hzball
  let q : WithLp 2 (X × ℝ) := Q (z - x)
  have hqnorm : ‖q‖ < R / 2 := by
    change ‖Q (z - x)‖ < R / 2
    rw [Q.norm_map]
    simpa only [Metric.mem_ball, dist_eq_norm] using hzball
  have hy : ‖q.fst‖ < R := (WithLp.norm_fst_le _ q).trans_lt (by linarith)
  have ht : |q.snd| < R := by
    have hh := (WithLp.norm_snd_le _ q).trans_lt (by linarith : ‖q‖ < R)
    simpa only [Real.norm_eq_abs] using hh
  have hcoord : x + Q.symm (WithLp.toLp 2 (q.fst, q.snd)) = z := by
    have hqp : WithLp.toLp 2 (q.fst, q.snd) = q := rfl
    rw [hqp]
    change x + Q.symm (Q (z - x)) = z
    rw [Q.symm_apply_apply, add_comm, sub_add_cancel]
  have hlocal : φ q.fst < q.snd := by
    exact (hΩ q.fst q.snd (hy.trans hRlt) (by
      exact ht.trans hRlt)).mp (by simpa [hcoord] using hzΩ)
  have hzD : (q.fst, q.snd) ∈ D := by
    refine ⟨mem_ball_zero_iff.mpr hy, hlocal, ?_⟩
    exact lt_of_le_of_lt (le_abs_self _) (ht.trans hRhalf)
  rw [← hcoord]
  exact Set.mem_image_of_mem H hzD

end PaperFormalization.Internal

end
