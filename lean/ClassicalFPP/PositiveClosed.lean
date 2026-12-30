import ClassicalFPP.PositiveSolutions
import Mathlib.Topology.Maps.Proper.Basic

/-! Closedness of the sets of parameters admitting solutions of prescribed sign. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (D : Module.End ℝ E) (d : ℝ)
  (S : Submodule ℝ E) (w : E)

theorem closed_exists_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {P : X → Y → Prop}
    (h : IsClosed {z : X × Y | P z.1 z.2}) : IsClosed {x | ∃ y, P x y} := by
  have he : {x | ∃ y, P x y} = Prod.fst '' {z : X × Y | P z.1 z.2} := by
    ext x
    exact ⟨fun ⟨y,hy⟩ ↦ ⟨(x,y),hy,rfl⟩,fun ⟨⟨x',y⟩,hy,hxy⟩ ↦ by
      change x' = x at hxy
      exact hxy ▸ (show ∃ v, P x' v from ⟨y,hy⟩)⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

/-- Parameters for which one normalized solution belongs to a given set. -/
def locus (T : Set E) : Set ℝ :=
  {t | ∃ f c, Solution D d S w t f c ∧ f ∈ T}

theorem closed_locus {T : Set E} (hT : IsClosed T) :
    IsClosed (locus D d S w T) := by
  let U := sphere (0 : E × ℝ) 1
  have hU (p : ↥U) : ‖p.val‖ = 1 := by
    simpa only [U,mem_sphere,dist_zero_right] using p.property
  let P (t : ℝ) (p : ↥U) := p.val.1 ∈ S ∧ 0 ≤ p.val.2 ∧
    pencil D d t p.val.1 = p.val.2 • w ∧ p.val.1 ∈ T
  have h : locus D d S w T = {t | ∃ p : ↥U, P t p} := by
    ext t
    constructor
    · rintro ⟨f,c,⟨hf,hc,he,hn⟩,ht⟩
      exact ⟨⟨(f,c),by simpa only [U,mem_sphere,dist_zero_right]⟩,hf,hc,he,ht⟩
    rintro ⟨p,hf,hc,he,ht⟩
    exact ⟨_,_,⟨hf,hc,he,hU p⟩,ht⟩
  rw [h]
  apply closed_exists_compact (P := P)
  have hf : Continuous fun z : ℝ × ↥U ↦ z.2.val.1 :=
    (continuous_subtype_val.comp continuous_snd).fst
  have hc : Continuous fun z : ℝ × ↥U ↦ z.2.val.2 :=
    (continuous_subtype_val.comp continuous_snd).snd
  have ht : Continuous fun z : ℝ × ↥U ↦ z.1 := continuous_fst
  have hp : Continuous fun z : ℝ × ↥U ↦ pencil D d z.1 z.2.val.1 :=
    (((continuous_const.sub ht).add (ht.mul continuous_const)).smul hf).sub
      (ht.smul (D.continuous_of_finiteDimensional.comp hf))
  exact (S.closed_of_finiteDimensional.preimage hf).inter
    ((isClosed_le continuous_const hc).inter
      ((isClosed_eq hp (hc.smul continuous_const)).inter (hT.preimage hf)))

end ClassicalFPP.PositiveResolvent
