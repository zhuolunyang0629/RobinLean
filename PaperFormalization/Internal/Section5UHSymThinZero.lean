module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section5UHOddRepresentative
public import PaperFormalization.Internal.Section5UHContactSidedness
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith

/-! # Lemma 5.5, symmetric thin step: the face data vanish at the contact

In the symmetric clause the face datum
`gᵢ(t) = vM (a + Q⁻¹ (t, ±ε/2 + hᵢ t))` vanishes at `t = 0`. Near the contact point `pᵢ` of `Dᵢ`, contact sidedness
(`section5_contact_sidedness`) shows that `Dᵢ` is the strict epigraph/hypograph of the (shifted) face graph, which is
even in `t_j` (graph reflection symmetry); so `Dᵢ ∩ (small cylinder)` is reflection invariant, the odd representative lemma makes the continuous representative `vM`
odd there, hence zero on the axis, and `vM pᵢ = 0` by continuity on `closure Dᵢ`.

* `section5_uh_symthin_shift`, `section5_uh_symthin_mem_shift`: vertical shifts in the chart (the first is a
  renamed copy of `section2_fixed_family_shift`); `section5_uh_symthin_recover`.
* `section5_uh_symthin_zero_core`: the abstract argument (one inclusion).
* `section5_uh_symthin_face_zero`: both faces, in the configuration of Lemma 5.5. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_uh_symthin_shift {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t c : ℝ) :
    Q.symm (WithLp.toLp 2 (y, t)) +
        c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) =
      Q.symm (WithLp.toLp 2 (y, t + c)) := by
  apply Q.injective
  rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  simp

theorem section5_uh_symthin_recover {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (w : EuclideanSpace ℝ (Fin n)) :
    Q.symm (WithLp.toLp 2 ((Q w).fst, (Q w).snd)) = w :=
  Q.symm_apply_apply w

theorem section5_uh_symthin_mem_shift {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c : ℝ) (T : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    a + Q.symm (WithLp.toLp 2 (y, z)) ∈ (fun x => a + x + c •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' T ↔
      Q.symm (WithLp.toLp 2 (y, z - c)) ∈ T := by
  have key : a + Q.symm (WithLp.toLp 2 (y, z)) = a + Q.symm (WithLp.toLp 2 (y, z - c)) + c •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    rw [add_assoc, section5_uh_symthin_shift, sub_add_cancel]
  rw [key]
  refine Function.Injective.mem_set_image ?_
  intro x x' hxx'
  simpa using hxx'

theorem section5_uh_symthin_zero_core {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (T : Set (EuclideanSpace ℝ (Fin n))) (hT : IsOpen T) (c r d : ℝ) (hr : 0 < r)
    (hd : |d| = 1) (P : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → Prop)
    (hside : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z - c| < r →
      (a + Q.symm (WithLp.toLp 2 (y, z)) ∈ T ↔ P y z))
    (heven : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r →
      (P (y - (2 * y j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) z ↔ P y z))
    (haxis : ∀ s : ℝ, 0 < s → s < r → P 0 (c + d * s))
    (vM w : EuclideanSpace ℝ (Fin n) → ℝ) (hvM : ContinuousOn vM (closure T))
    (hvMw : vM =ᵐ[volume.restrict T] w)
    (hodd : ∀ᵐ x ∂volume.restrict T, w (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -w x) :
    vM (a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c))) = 0 := by
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have ht : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd :=
    (WithLp.continuous_snd 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hrec : ∀ x : EuclideanSpace ℝ (Fin n), a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd)) = x :=
    fun x => by rw [section5_uh_symthin_recover, add_sub_cancel]
  have hside' : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ < r → |(Q (x - a)).snd - c| < r →
      (x ∈ T ↔ P (Q (x - a)).fst (Q (x - a)).snd) := fun x hy hz => by
    have := hside _ _ hy hz
    rwa [hrec x] at this
  have hQs : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      Q (a + Q.symm (WithLp.toLp 2 (y, z)) - a) = WithLp.toLp 2 (y, z) := fun y z => by
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hnr : ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      ‖y - (2 * y j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))‖ = ‖y‖ := fun y => by
    rw [← section5ReflE_apply]
    exact (section5ReflE j).norm_map y
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    T ∩ ({x | ‖(Q (x - a)).fst‖ < r} ∩ {x | |(Q (x - a)).snd - c| < r})
  have hSo : IsOpen S := hT.inter ((isOpen_lt (continuous_norm.comp hp) continuous_const).inter
    (isOpen_lt ((ht.sub continuous_const).abs) continuous_const))
  have hinv : ∀ x, x ∈ S ↔ a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd)) ∈ S := by
    intro x
    have hy' := hside (((Q (x - a)).fst - (2 * (Q (x - a)).fst j) •
      (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))))) (Q (x - a)).snd
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, hQs, WithLp.toLp_fst, WithLp.toLp_snd, hnr]
    constructor
    · rintro ⟨hxT, hy, hz⟩
      refine ⟨?_, hy, hz⟩
      rw [hy' (by rw [hnr]; exact hy) hz, heven _ _ hy]
      exact (hside' x hy hz).1 hxT
    · rintro ⟨hxT, hy, hz⟩
      refine ⟨?_, hy, hz⟩
      rw [hy' (by rw [hnr]; exact hy) hz, heven _ _ hy] at hxT
      exact (hside' x hy hz).2 hxT
  have hST : S ⊆ T := Set.inter_subset_left
  have hodd' := section5_odd_continuous_representative n a Q j S vM w hSo hinv
    (hvM.mono (hST.trans subset_closure)) (ae_restrict_of_ae_restrict_of_subset hST hvMw)
    (ae_restrict_of_ae_restrict_of_subset hST hodd)
  -- the axis points `x s = a + Q⁻¹ (0, c + d s)`, `0 < s < r`
  let e : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
  let xs : ℝ → EuclideanSpace ℝ (Fin n) := fun s =>
    a + (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c)) + (d * s) • e)
  have hxs : ∀ s, xs s = a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c + d * s)) :=
    fun s => by simp only [xs, e]; rw [section5_uh_symthin_shift]
  have hxs_cont : Continuous xs :=
    continuous_const.add (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))
  have hxs0 : xs 0 = a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c)) := by
    simp only [xs, mul_zero, zero_smul, add_zero]
  have hmemS : ∀ s, 0 < s → s < r → xs s ∈ S := by
    intro s hs hsr
    have hz : |c + d * s - c| < r := by
      rw [add_sub_cancel_left, abs_mul, hd, one_mul, abs_of_pos hs]
      exact hsr
    have hy : ‖(0 : EuclideanSpace ℝ (Fin (n - 1)))‖ < r := by rw [norm_zero]; exact hr
    rw [hxs]
    refine ⟨(hside _ _ hy hz).2 (haxis s hs hsr), ?_, ?_⟩
    · show ‖(Q (_ - a)).fst‖ < r
      rw [hQs]
      exact hy
    · show |(Q (_ - a)).snd - c| < r
      rw [hQs]
      exact hz
  have hzero : ∀ s, 0 < s → s < r → vM (xs s) = 0 := by
    intro s hs hsr
    have hfix : a + Q.symm (WithLp.toLp 2 ((Q (xs s - a)).fst - (2 * (Q (xs s - a)).fst j) •
        (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (xs s - a)).snd)) = xs s := by
      rw [hxs, hQs]
      simp
    have h1 : vM (a + Q.symm (WithLp.toLp 2 ((Q (xs s - a)).fst - (2 * (Q (xs s - a)).fst j) •
        (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (xs s - a)).snd))) = -vM (xs s) :=
      hodd' (xs s) (hmemS s hs hsr)
    rw [hfix] at h1
    linarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 r := Ioo_mem_nhdsGT hr
  have htend : Tendsto xs (𝓝[>] (0 : ℝ)) (𝓝 (xs 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hxs_cont.tendsto 0)
  have hmem : xs 0 ∈ closure T :=
    mem_closure_of_tendsto htend (hev.mono fun s hs => hST (hmemS s hs.1 hs.2))
  have htend' : Tendsto xs (𝓝[>] (0 : ℝ)) (𝓝[closure T] (xs 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, hev.mono fun s hs => subset_closure (hST (hmemS s hs.1 hs.2))⟩
  have hlim : Tendsto (fun s => vM (xs s)) (𝓝[>] (0 : ℝ)) (𝓝 (vM (xs 0))) :=
    (hvM (xs 0) hmem).tendsto.comp htend'
  have hlim0 : Tendsto (fun s => vM (xs s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun s hs => (hzero s hs.1 hs.2).symm)
  rw [← hxs0]
  exact tendsto_nhds_unique hlim hlim0

theorem section5_uh_symthin_face_zero {n : ℕ} (hn : 2 ≤ n) (σ : ℝ≥0) {R₀ ε c₁ c₂ : ℝ} (hR₀ : 0 < R₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_c1 : ∀ i, section2_has_c1beta_boundary σ (B i))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgraphs : section3_graph_geometry R₀ c₁ c₂ h)
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩
      closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (a : EuclideanSpace ℝ (Fin n)) (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n))))
    (j : Fin (n - 1))
    (heven : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      h i (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = h i t)
    (vM w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hvM : ∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvMw : vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] w)
    (hodd : ∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), w (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -w x) :
    ∀ i, vM (a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
      (if i = 0 then ε / 2 else -ε / 2) + h i 0))) = 0 := by
  have hB8 := section5_contact_sidedness n hn σ R₀ B hR₀ hB_c1
  have hr := hB8.choose_spec.1
  have hrR := hB8.choose_spec.2.1
  have hside := hB8.choose_spec.2.2 Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces
  have hball : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < hB8.choose → y ∈ Metric.ball 0 R₀ :=
    fun y hy => mem_ball_zero_iff.2 (hy.trans hrR)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [ite_eq_left (rfl : (0 : Fin 2) = 0), (hgraphs.1 0).1, add_zero]
    refine section5_uh_symthin_zero_core a Q j (D 0) (D 0).isOpen (ε / 2) hB8.choose 1 hr (by simp)
      (fun y z => h 0 y < z - ε / 2) ?_ ?_ ?_ vM w (hvM 0)
      (ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hvMw)
      (ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hodd)
    · intro y z hy hz
      have hpl := hplacement 0
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0)] at hpl
      rw [hpl, section5_uh_symthin_mem_shift]
      exact (hside y (z - ε / 2) hy hz).1
    · intro y z hy
      show h 0 _ < z - ε / 2 ↔ h 0 y < z - ε / 2
      rw [heven 0 y (hball y hy)]
    · intro s hs _
      show h 0 0 < ε / 2 + 1 * s - ε / 2
      rw [(hgraphs.1 0).1]
      linarith
  · rw [ite_eq_right h10, (hgraphs.1 1).1, add_zero]
    refine section5_uh_symthin_zero_core a Q j (D 1) (D 1).isOpen (-ε / 2) hB8.choose (-1) hr (by simp)
      (fun y z => z - -ε / 2 < h 1 y) ?_ ?_ ?_ vM w (hvM 1)
      (ae_restrict_of_ae_restrict_of_subset Set.subset_union_right hvMw)
      (ae_restrict_of_ae_restrict_of_subset Set.subset_union_right hodd)
    · intro y z hy hz
      have hpl := hplacement 1
      rw [ite_eq_right h10] at hpl
      rw [hpl, section5_uh_symthin_mem_shift]
      exact (hside y (z - -ε / 2) hy hz).2
    · intro y z hy
      show z - -ε / 2 < h 1 _ ↔ z - -ε / 2 < h 1 y
      rw [heven 1 y (hball y hy)]
    · intro s hs _
      show -ε / 2 + -1 * s - -ε / 2 < h 1 0
      rw [(hgraphs.1 1).1]
      linarith

end PaperFormalization.Internal

end
