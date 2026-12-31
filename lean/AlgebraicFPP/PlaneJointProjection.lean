import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFibre

/-! Restriction to simultaneous weights of the two compact rows. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {V X Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

/-- The projection is specified only on ordinary eigenvectors. -/
theorem component (T : End ℂ Y) (z : ℂ) :
    ∃ p : End ℂ Y, ∀ w y, T y = w • y → p y = if w = z then y else 0 := by
  let L := T.eigenspace z
  let M := ⨆ a ∈ {x : ℂ | x ≠ z}, T.eigenspace a
  have hd : Disjoint L M := T.eigenspaces_iSupIndep.disjoint_biSup
    (show z ∉ {x : ℂ | x ≠ z} by simp)
  let f := M.mkQ.comp L.subtype
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro x hx
    have h : M.mkQ x.val = 0 := hx
    have hm := LinearMap.mem_ker.mpr h
    rw [Submodule.ker_mkQ] at hm
    exact (Submodule.mem_bot _).mpr (Subtype.ext (Submodule.disjoint_def.mp hd x x.property hm))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨L.subtype.comp (g.comp M.mkQ),fun w y hy ↦ ?_⟩
  split
  · next he =>
      subst w
      let v : L := ⟨y,Module.End.mem_eigenspace_iff.mpr hy⟩
      exact congrArg L.subtype (LinearMap.congr_fun hg v)
  next hn =>
    have hm : y ∈ M := Submodule.mem_iSup_of_mem w
      (Submodule.mem_iSup_of_mem hn (Module.End.mem_eigenspace_iff.mpr hy))
    have he : M.mkQ y = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    simp only [LinearMap.comp_apply,he,map_zero]

theorem joint (T : Fin r → End ℂ Y) (z : Fin r → ℂ) (s : Finset (Fin r)) :
    ∃ p : End ℂ Y, ∀ (w : Fin r → ℂ) y, (∀ i, T i y = w i • y) →
      p y = if ∀ i ∈ s, w i = z i then y else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := component (T i) (z i)
    refine ⟨q.comp p,fun w y hy ↦ ?_⟩
    rw [LinearMap.comp_apply,hp w y hy]
    simp only [Finset.forall_mem_insert]
    split
    · rw [hq _ _ (hy i)]
      split_ifs <;> grind
    · rw [map_zero]
      split_ifs <;> grind

#print axioms joint
end CompactPlane
end ClassicalFPP.SectionSeven
