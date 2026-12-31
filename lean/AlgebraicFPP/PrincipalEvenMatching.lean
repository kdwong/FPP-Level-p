import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalPermutation
import AlgebraicFPP.PrincipalFrameOrder
import AlgebraicFPP.SpinLineSymmetry

/-! Reordering only the longer row realizes the required determinant. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 390000

namespace ClassicalFPP.SectionSeven.Axes.RealFrame
open Equiv SectionSix.AxisOrder

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {n c d : ℕ} (f : RealFrame L R n c)

theorem reorder_axis (u : Perm (Fin n)) (i : Fin n ⊕ Fin c) :
    (f.reorder u).axis i = f.axis ((Equiv.sumCongr u (1 : Perm (Fin c))) i) := by
  cases f <;> cases i <;> rfl

theorem even_matching {I : Type} [Fintype I]
    (hn : 1 < n) (src : I ↪ L ⊕ R) (dst : I ↪ Fin n ⊕ Fin c) :
    ∃ (u : Perm (Fin n)) (p : Perm (L ⊕ R)), Perm.sign p = 1 ∧
      ∀ i, p (src i) = (f.reorder u).axis (dst i) := by
  obtain ⟨p,hp⟩ := perm_matching src (dst.trans f.axis.toEmbedding)
  obtain ⟨u,hu⟩ := orientation_perm hn (Perm.sign p)⁻¹
  let r := Equiv.sumCongr u (1 : Perm (Fin c))
  refine ⟨u,f.axis.permCongr r * p,?_,fun i ↦ ?_⟩
  · rw [map_mul,Perm.sign_permCongr,Perm.sign_sumCongr,hu,map_one,mul_one,inv_mul_cancel]
  · rw [Perm.mul_apply,hp,reorder_axis]
    exact congrArg (fun a ↦ f.axis (r a)) (f.axis.symm_apply_apply (dst i))

def splitPairs (c d : ℕ) : Fin c ⊕ Fin c ↪ Fin (c+d) ⊕ Fin c :=
  ⟨Sum.map (firstAxes c d) id, by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((firstAxes c d).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)⟩

#print axioms even_matching
end ClassicalFPP.SectionSeven.Axes.RealFrame
