module

public import PaperFormalization.Internal.Section2CoercivityOfRellichCompactness
public import PaperFormalization.Internal.Section2VariationalGlue
import PaperFormalization.Internal.Section2ZeroEnergy
import PaperFormalization.Internal.CoerciveCompactness
import PaperFormalization.Internal.CoerciveAffineMinimizer

/-! # Coercivity and unique minimization conditional on Rellich compactness -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- `isCoercive_of_compact_coordinate_of_energy_control` for a restricted form, over an abstract
ambient space: there the instance paths of the restricted form unify cheaply. -/
private theorem isCoercive_restrict_of_compact_coordinate
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Z : ClosedSubmodule ℝ X) (Y V : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (PZ : ↥Z →L[ℝ] Y) (GZ : ↥Z →L[ℝ] V) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (BZ : ↥Z →L[ℝ] ↥Z →L[ℝ] ℝ) (hBZ : ∀ x y : ↥Z, BZ x y = B x y)
    (hcompact : ∀ x : ℕ → ↥Z, (∀ j, ‖x j‖ ≤ 1) →
      ∃ p : Y, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun j ↦ PZ (x (s j))) atTop (𝓝 p))
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖PZ x‖ ^ 2 + ‖GZ x‖ ^ 2) (hnonneg : ∀ u, 0 ≤ B u u)
    (hcontrol : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖GZ x‖ ^ 2 ≤ C * BZ x x)
    (hrigid : ∀ x, BZ x x = 0 → x = 0) : IsCoercive BZ :=
  isCoercive_of_compact_coordinate_of_energy_control ↥Z Y V PZ GZ BZ hcompact hnorm
    (fun z => (hnonneg z.val).trans_eq (hBZ z z).symm) hcontrol hrigid

theorem section2_energy_coercive_on_zero_trace_of_r15 (hR15 : ∀ (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
  let E := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (W : Set E)
  let H := Sobolev.h1_subspace W
  Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
  ∀ u : ℕ → H, Bornology.IsBounded (Set.range u) →
    ∃ v : Lp ℝ 2 μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ (u (s j)).val.fst) atTop (𝓝 v)) :
∀ (n : ℕ) (hn : 2 ≤ n)
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
  (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
  (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
  (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
  (hgap : ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
  (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
  let E := EuclideanSpace ℝ (Fin n);
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))));
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk;
  IsConnected (Ω : Set E) → (∀ i, IsConnected (D i : Set E)) →
  ∃ c : ℝ, 0 < c ∧ ∀ z : P, z ∈ A (0 : Lp ℝ 2 σ) → c * ‖z‖ ^ 2 ≤ I z := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk E P σ A I hΩc hDc
  letI : NormedAddCommGroup ↥P := inferInstance
  letI : NormedSpace ℝ ↥P := inferInstance
  letI : CompleteSpace ↥P := inferInstance
  have hform : ∃ B : P →L[ℝ] P →L[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) ∧ ∀ u, B u u = I u :=
    (section2_exists_energy_form n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk).elim fun B hB =>
        ⟨B, hB.1, hB.2.1, hB.2.2.2⟩
  have hsub : ∃ Z : ClosedSubmodule ℝ P, (Z : Set P) = A (0 : Lp ℝ 2 σ) :=
    section2_exists_zero_trace_closed_submodule n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap
  have hgradient : ∀ u : P, ‖u.val.fst.snd‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2 ≤
      max 1 (max (k 0)⁻¹ (k 1)⁻¹) * I u :=
    section2_gradient_norm_sq_le_energy n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk
  have hrigidity : ∀ z : P, z ∈ A (0 : Lp ℝ 2 σ) → I z = 0 → z = 0 :=
    section2_zero_energy_rigidity n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk hΩc hDc
  clear_value A I
  exact hform.elim fun B hB => hsub.elim fun Z hZ =>
    (exists_restricted_bilin_on_closedSubmodule P Z B).elim fun BZ hBZ =>
      (section2_exists_coordinate_maps_on_closed_submodule n Ω D Z).elim fun PZ hP =>
        hP.elim fun GZ hPG => by
          letI : NormedAddCommGroup ↥Z := inferInstance
          letI : NormedSpace ℝ ↥Z := inferInstance
          letI : CompleteSpace ↥Z := inferInstance
          have hZmem (z : P) : z ∈ Z ↔ z ∈ A (0 : Lp ℝ 2 σ) := Set.ext_iff.mp hZ z
          have hmem (z : ↥Z) : z.val ∈ A (0 : Lp ℝ 2 σ) :=
            (hZmem z.val).mp z.property
          have hdiag (z : ↥Z) : BZ z z = I z.val :=
            (hBZ z z).trans (hB.2.2 z.val)
          have hcompact := section2_r20c'_of_r15 hR15 n Ω D hΩ_bounded
            hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap Z PZ
            (fun z => ⟨(hPG.1 z).1, (hPG.1 z).2.1⟩)
          have hcontrol : ∃ C : ℝ, 0 < C ∧ ∀ z : ↥Z, ‖GZ z‖ ^ 2 ≤ C * BZ z z := by
            refine ⟨max 1 (max (k 0)⁻¹ (k 1)⁻¹), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
            intro z
            have hG : ‖GZ z‖ ^ 2 =
                ‖z.val.val.fst.snd‖ ^ 2 + ‖z.val.val.snd.snd‖ ^ 2 :=
              (WithLp.prod_norm_sq_eq_of_L2 (GZ z)).trans
                (congrArg₂ (fun a b : ℝ => a + b)
                  (congrArg (fun v => ‖v‖ ^ 2) (hPG.1 z).2.2.1)
                  (congrArg (fun v => ‖v‖ ^ 2) (hPG.1 z).2.2.2))
            exact hG.trans_le ((hgradient z.val).trans_eq
              (congrArg (fun t : ℝ => max 1 (max (k 0)⁻¹ (k 1)⁻¹) * t) (hdiag z).symm))
          have hrigid : ∀ z : ↥Z, BZ z z = 0 → z = 0 := by
            intro z hz
            apply Subtype.ext
            exact hrigidity z.val (hmem z) ((hdiag z).symm.trans hz)
          have hcoercive := isCoercive_restrict_of_compact_coordinate
            P Z
            (WithLp 2 (Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
              closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) ×
              Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))))
            (WithLp 2 (Lp (EuclideanSpace ℝ (Fin n)) 2
              (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n)))   \
              closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) ×
              Lp (EuclideanSpace ℝ (Fin n)) 2
                (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))))
            PZ GZ B BZ hBZ hcompact hPG.2 hB.2.1 hcontrol hrigid
          exact (exists_coercive_const_of_restricted_isCoercive P Z B BZ hBZ hcoercive).elim
            fun c hc => ⟨c, hc.1, fun z hz => by
              have hzZ : z ∈ Z := (hZmem z).mpr hz
              exact (hc.2 ⟨z, hzZ⟩).trans_eq (hB.2.2 z)⟩

theorem section2_exists_unique_energy_minimizer_of_r15 (hR15 : ∀ (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
  let E := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (W : Set E)
  let H := Sobolev.h1_subspace W
  Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
  ∀ u : ℕ → H, Bornology.IsBounded (Set.range u) →
    ∃ v : Lp ℝ 2 μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ (u (s j)).val.fst) atTop (𝓝 v)) :
∀ (n : ℕ) (hn : 2 ≤ n)
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
  (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
  (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
  (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
  (hgap : ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
  (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i),
  let E := EuclideanSpace ℝ (Fin n);
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))));
  let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap;
  let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk;
  IsConnected (Ω : Set E) → (∀ i, IsConnected (D i : Set E)) →
  ∀ φ : Lp ℝ 2 σ,
    Section2.mem_hhalf_boundary n hn Ω hΩ_bounded hΩ_lipschitz φ →
    ∃! u : P, u ∈ A φ ∧ ∀ v : P, v ∈ A φ → I u ≤ I v := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk E P σ A I hΩc hDc φ hφ
  letI : NormedAddCommGroup ↥P := inferInstance
  letI : NormedSpace ℝ ↥P := inferInstance
  letI : CompleteSpace ↥P := inferInstance
  have hform : ∃ B : P →L[ℝ] P →L[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) ∧ ∀ u, B u u = I u :=
    (section2_exists_energy_form n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap γ hγ k hk).elim fun B hB =>
        ⟨B, hB.1, hB.2.1, hB.2.2.2⟩
  have hsub : ∃ Z : ClosedSubmodule ℝ P, (Z : Set P) = A (0 : Lp ℝ 2 σ) :=
    section2_exists_zero_trace_closed_submodule n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap
  have hlift : ∃ l : P, l ∈ A φ :=
    section2_exists_admissible_of_mem_hhalf_boundary n hn Ω D hΩ_bounded hΩ_lipschitz
      hD_lipschitz hD_inside hclearance hgap φ hφ
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ z : P,
      z ∈ A (0 : Lp ℝ 2 σ) → c * ‖z‖ ^ 2 ≤ I z :=
    section2_energy_coercive_on_zero_trace_of_r15 hR15 n hn Ω D
      hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk hΩc hDc
  have htranslate : ∀ l : P, l ∈ A φ → ∀ u : P,
      u ∈ A φ ↔ (u - l) ∈ A (0 : Lp ℝ 2 σ) :=
    section2_mem_admissible_iff_sub_mem_zero n hn Ω D hΩ_bounded
      hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap φ
  clear_value A I
  exact hform.elim fun B hB => hsub.elim fun Z hZ => hlift.elim fun l hl => by
    have hZmem (z : P) : z ∈ Z ↔ z ∈ A (0 : Lp ℝ 2 σ) := Set.ext_iff.mp hZ z
    have hcoerciveZ : ∃ c : ℝ, 0 < c ∧ ∀ z : ↥Z, c * ‖z‖ ^ 2 ≤ B z z :=
      hcoercive.elim fun c hc => ⟨c, hc.1, fun z =>
        (hc.2 z.val ((hZmem z.val).mp z.property)).trans_eq (hB.2.2 z.val).symm⟩
    have haff (u : P) : u ∈ A φ ↔ (u - l) ∈ Z :=
      (htranslate l hl u).trans (hZmem (u - l)).symm
    have hpred (u : P) :
        ((u - l) ∈ Z ∧ ∀ v : P, (v - l) ∈ Z → B u u ≤ B v v) ↔
          (u ∈ A φ ∧ ∀ v : P, v ∈ A φ → I u ≤ I v) := by
      constructor
      · intro hu
        refine ⟨(haff u).mpr hu.1, fun v hv => ?_⟩
        exact (hB.2.2 u).symm.trans_le
          ((hu.2 v ((haff v).mp hv)).trans_eq (hB.2.2 v))
      · intro hu
        refine ⟨(haff u).mp hu.1, fun v hv => ?_⟩
        exact (hB.2.2 u).trans_le
          ((hu.2 v ((haff v).mpr hv)).trans_eq (hB.2.2 v).symm)
    exact (exists_unique_affine_minimizer_of_symm_coercive_on Z B hB.1 hcoerciveZ l).elim
      fun u hu huniq => ⟨u, (hpred u).mp hu, fun v hv => huniq v ((hpred v).mpr hv)⟩

end PaperFormalization.Internal

end
