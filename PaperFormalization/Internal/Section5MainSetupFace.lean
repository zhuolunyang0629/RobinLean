module

public import PaperFormalization.Internal.Section5UHReflection
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # The face datum is odd near the contact (symmetric add-on to the thin-regime setup)

`section5_setup_face_odd`: if the inclusion `Dᵢ` lies, near the contact, strictly on one side of its face
(the sidedness `section5_contact_sidedness`, transported by the placement), the graph is even in `t_j`,
and a representative `vM` continuous on `closure Dᵢ` is odd on `Dᵢ ∩ refl⁻¹ Dᵢ`, then the face datum
`g t = vM (face t)` is odd in `t_j` near `0` (limit along the inward normal). -/

set_option autoImplicit false

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

/-- A frame point is the base point plus a multiple of the frame normal. -/
theorem section5_setup_frame {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (c : ℝ) :
    Q.symm (WithLp.toLp 2 (t, c)) = Q.symm (WithLp.toLp 2 (t, (0 : ℝ))) +
      c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
  rw [← map_smul, ← map_add, ← WithLp.toLp_smul, ← WithLp.toLp_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero, smul_eq_mul, mul_one, zero_add]

/-- The linear part of the reflection on frame points. -/
theorem section5_setup_reflL_frame {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (t : EuclideanSpace ℝ (Fin (n - 1))) (c : ℝ) :
    section5ReflL Q j (Q.symm (WithLp.toLp 2 (t, c))) = Q.symm (WithLp.toLp 2 (section5ReflE j t, c)) := by
  simp [section5ReflL]

theorem section5_setup_face_odd {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) {Bi Di : Set (EuclideanSpace ℝ (Fin n))} {s0 sg : ℝ}
    (hDi : Di = (fun x => a + x + s0 •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' Bi)
    {hi : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hhc : ContinuousAt hi 0) (hh0 : hi 0 = 0)
    (heven : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, hi (section5ReflE j t) = hi t)
    (hsg : sg = 1 ∨ sg = -1)
    (hside : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
      (Q.symm (WithLp.toLp 2 (y, z)) ∈ Bi ↔ 0 < sg * (z - hi y)))
    {refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hrefl : ∀ x, refl x = a + section5ReflL Q j (x - a))
    {vM : EuclideanSpace ℝ (Fin n) → ℝ} (hvM : ContinuousOn vM (closure Di))
    (hodd : ∀ x ∈ Di ∩ refl ⁻¹' Di, vM (refl x) = -vM x)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      g t = vM (a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)))) :
    ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), g (section5ReflE j t) = -g t := by
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have hrc : Continuous refl := by
    have hfun : refl = fun x => a + section5ReflL Q j (x - a) := funext hrefl
    rw [hfun]
    fun_prop
  have hsg1 : sg * sg = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hsgabs : |sg| = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hE0 : section5ReflE j (0 : EuclideanSpace ℝ (Fin (n - 1))) = 0 := map_zero _
  have hLe : section5ReflL Q j e = e := by
    rw [he, section5_setup_reflL_frame, hE0]
  have hreflpt : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (c s : ℝ),
      refl (a + Q.symm (WithLp.toLp 2 (y, c)) + s • e) =
        a + Q.symm (WithLp.toLp 2 (section5ReflE j y, c)) + s • e := by
    intro y c s
    rw [hrefl, add_assoc a, add_sub_cancel_left, map_add, map_smul, section5_setup_reflL_frame, hLe,
      ← add_assoc]
  -- points strictly inside `Di` on the inner side of the face over `y`
  have hin : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), ‖y‖ < r → |hi y| < r / 2 → ∀ s : ℝ, 0 < s → s < r / 2 →
      a + Q.symm (WithLp.toLp 2 (y, s0 + hi y)) + (sg * s) • e ∈ Di := by
    intro y hy hhy s hs hs2
    rw [hDi]
    refine ⟨Q.symm (WithLp.toLp 2 (y, hi y + sg * s)), ?_, ?_⟩
    · have hz : |hi y + sg * s| < r := by
        calc |hi y + sg * s| ≤ |hi y| + |sg * s| := abs_add_le _ _
          _ = |hi y| + s := by rw [abs_mul, hsgabs, one_mul, abs_of_pos hs]
          _ < r := by linarith
      rw [hside y _ hy hz]
      have : sg * (hi y + sg * s - hi y) = s := by
        calc sg * (hi y + sg * s - hi y) = (sg * sg) * s := by ring
          _ = s := by rw [hsg1, one_mul]
      rw [this]
      exact hs
    · show a + Q.symm (WithLp.toLp 2 (y, hi y + sg * s)) + s0 • e =
        a + Q.symm (WithLp.toLp 2 (y, s0 + hi y)) + (sg * s) • e
      rw [section5_setup_frame Q y (hi y + sg * s), section5_setup_frame Q y (s0 + hi y)]
      simp only [add_smul]
      abel
  have hev1 : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), |hi t| < r / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), hi t ∈ Set.Ioo (-(r / 2)) (r / 2) :=
      hhc.eventually (Ioo_mem_nhds (by rw [hh0]; linarith) (by rw [hh0]; linarith))
    exact h1.mono fun t ht => abs_lt.2 ht
  have hev2 : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), ‖t‖ < r := by
    have h1 := Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (n - 1))) hr
    exact Filter.mem_of_superset h1 (fun t ht => by simpa using ht)
  filter_upwards [hev1, hev2] with t ht1 ht2
  have hEt : ‖section5ReflE j t‖ = ‖t‖ := (section5ReflE j).norm_map t
  have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    rw [mem_ball_zero_iff]; linarith
  have hEtR : section5ReflE j t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    rw [mem_ball_zero_iff, hEt]; linarith
  have hev := heven t htR
  set S := Di ∩ refl ⁻¹' Di with hS
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun s => a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) + (sg * s) • e
  have hpS : ∀ s : ℝ, 0 < s → s < r / 2 → p s ∈ S := by
    intro s hs hs2
    refine ⟨hin t ht2 ht1 s hs hs2, ?_⟩
    show refl (a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) + (sg * s) • e) ∈ Di
    rw [hreflpt, ← hev]
    exact hin (section5ReflE j t) (by rw [hEt]; exact ht2) (by rw [hev]; exact ht1) s hs hs2
  have hpc : Continuous p := by
    show Continuous fun s : ℝ => a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) + (sg * s) • e
    fun_prop
  have hcl : p 0 ∈ closure S := by
    have htend : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) :=
      hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)] with s hs
    exact hpS s hs.1 hs.2
  have hSD : S ⊆ Di := Set.inter_subset_left
  have hclS : closure S ⊆ closure Di := closure_mono hSD
  have hreflS : Set.MapsTo refl (closure S) (closure Di) := fun x hx =>
    map_mem_closure hrc hx (fun y hy => hy.2)
  have hF : Set.EqOn (fun x => vM (refl x) + vM x) (fun _ => (0 : ℝ)) (closure S) := by
    refine Set.EqOn.of_subset_closure (s := S) ?_ ?_ continuousOn_const subset_closure le_rfl
    · intro x hx
      show vM (refl x) + vM x = 0
      rw [hodd x hx]
      ring
    · exact (hvM.comp hrc.continuousOn hreflS).add (hvM.mono hclS)
  have h1 : vM (refl (p 0)) + vM (p 0) = 0 := hF hcl
  have hp0 : p 0 = a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) := by
    show a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) + (sg * 0) • e = _
    rw [mul_zero, zero_smul, add_zero]
  have hrp0 : refl (p 0) = a + Q.symm (WithLp.toLp 2 (section5ReflE j t, s0 + hi t)) := by
    show refl (a + Q.symm (WithLp.toLp 2 (t, s0 + hi t)) + (sg * 0) • e) = _
    rw [hreflpt, mul_zero, zero_smul, add_zero]
  rw [hrp0, hp0] at h1
  rw [hg (section5ReflE j t) hEtR, hg t htR, hev]
  linarith

end PaperFormalization.Internal

end
