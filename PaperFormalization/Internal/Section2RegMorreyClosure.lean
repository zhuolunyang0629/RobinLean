module

public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Topology.MetricSpace.HolderNorm
public import PaperFormalization.Frozen.Section3SupNorm
import Mathlib.Topology.UniformSpace.UniformEmbedding

set_option autoImplicit false

public section
open scoped NNReal ENNReal Topology
namespace PaperFormalization.Internal
local notation "E" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))

/-- Extending a positive-exponent Hölder function preserves both extended norms. -/
theorem section2_morrey_closure_extension : ∀
    (n : ℕ) (β : ℝ≥0), 0 < β → ∀ (S : Set (E n)) (v : E n → ℝ),
  Section3.section3HolderSeminorm β S v < ⊤ →
  ∃ w : E n → ℝ, Set.EqOn w v S ∧
    ContinuousOn w (closure S) ∧
    Section3.section3HolderSeminorm β (closure S) w =
      Section3.section3HolderSeminorm β S v ∧
    Section3.section3SupNorm (closure S) w = Section3.section3SupNorm S v := by
  intro n β hβ S v hv
  classical
  let i : S → closure S := Set.inclusion subset_closure
  have hi : IsUniformEmbedding i := isUniformEmbedding_set_inclusion subset_closure
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hm : MemHolder β (fun x : S => v x) := eHolderNorm_lt_top.mp hv
  have hu := hm.holderWith.uniformContinuous hβ
  let G : closure S → ℝ := hi.isUniformInducing.isDenseInducing hd |>.extend (fun x : S => v x)
  have hGc : Continuous G :=
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hu).continuous
  have hGi (x : S) : G (i x) = v x :=
    uniformly_extend_of_ind hi.isUniformInducing hd hu x
  let w : E n → ℝ := fun x => if hx : x ∈ closure S then G ⟨x, hx⟩ else 0
  have hw (x : closure S) : w x = G x := by simp only [w, dite_eq_left x.2]
  have heq : Set.EqOn w v S := by
    intro x hx
    exact (hw (i ⟨x, hx⟩)).trans (hGi ⟨x, hx⟩)
  have hwc : ContinuousOn w (closure S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hGc.congr (fun x => (hw x).symm)
  have hGholder (C : ℝ≥0) (hC : HolderWith C β (fun x : S => v x)) :
      HolderWith C β G := by
    intro x y
    refine hd.induction_on₂ ?_ ?_ x y
    · exact isClosed_le (hGc.comp continuous_fst |>.edist (hGc.comp continuous_snd))
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          (ENNReal.continuous_rpow_const.comp continuous_edist))
    · intro x y
      simpa only [hGi, Subtype.edist_eq] using hC x y
  refine ⟨w, heq, hwc, ?_, ?_⟩
  · change eHolderNorm β (fun x : closure S => w x) = eHolderNorm β (fun x : S => v x)
    apply le_antisymm
    · unfold eHolderNorm
      apply le_iInf
      intro C
      apply le_iInf
      intro hC
      apply iInf₂_le C
      intro x y
      simpa only [hw] using hGholder C hC x y
    · unfold eHolderNorm
      apply le_iInf
      intro C
      apply le_iInf
      intro hC
      apply iInf₂_le C
      intro x y
      have hh := hC (i x) (i y)
      change edist (w x) (w y) ≤ (C : ℝ≥0∞) * edist x y ^ (β : ℝ) at hh
      simpa only [heq x.2, heq y.2] using hh
  · unfold Section3.section3SupNorm
    apply le_antisymm
    · apply iSup_le
      intro x
      rw [hw]
      refine hd.induction_on (p := fun z => ENNReal.ofReal ‖G z‖ ≤
        ⨆ y : S, ENNReal.ofReal ‖v y‖) x ?_ ?_
      · exact isClosed_le (ENNReal.continuous_ofReal.comp hGc.norm) continuous_const
      · intro y
        rw [hGi]
        exact le_iSup (fun y : S => ENNReal.ofReal ‖v y‖) y
    · apply iSup_le
      intro x
      rw [← heq x.2]
      exact le_iSup (fun y : closure S => ENNReal.ofReal ‖w y‖) (i x)
end PaperFormalization.Internal
