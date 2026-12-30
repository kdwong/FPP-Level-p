import SharedGK.Modules.Basic

/-! Normalization of a Cartan subalgebra by a change of one sign. -/

noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.OrthogonalReflection

variable {g J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
  (H : LieSubalgebra ℂ g) (e : Basis J ℂ H) (f : g ≃ₗ⁅ℂ⁆ g) (i : J)
  (hf : ∀ j, f (e j).val = if j = i then -(e j).val else (e j).val)

include hf in
theorem axis_normalizes : H.map f.toLieHom = H := by
  have expand (L : LieSubalgebra ℂ g) (a : H →ₗ[ℂ] g)
      (ha : ∀ j, a (e j) ∈ L) (X : H) : a X ∈ L := by
    rw [← e.sum_repr X, map_sum]
    exact L.toSubmodule.sum_mem fun j _ ↦ by
      rw [map_smul]
      exact L.smul_mem _ (ha j)
  apply le_antisymm
  · rintro _ ⟨X,hX,rfl⟩
    refine expand H (f.toLinearEquiv.toLinearMap.comp H.incl.toLinearMap) ?_ ⟨X,hX⟩
    intro j
    change f (e j).val ∈ H
    rw [hf]
    split
    · exact H.neg_mem (e j).property
    · exact (e j).property
  · intro X hX
    refine expand _ H.incl.toLinearMap ?_ ⟨X,hX⟩
    intro j
    by_cases h : j = i
    · refine ⟨-(e j).val,H.neg_mem (e j).property,?_⟩
      change f (-(e j).val) = (e j).val
      rw [map_neg,hf,if_pos h,neg_neg]
    · exact ⟨(e j).val,(e j).property,(hf j).trans (if_neg h)⟩

include hf in
theorem axis_pullback (hh : H.map f.toLieHom = H) (x : Dual ℂ H) (j : J) :
    e.dualBasis.repr (x.comp (f.ofSubalgebras H H hh).toLinearEquiv.toLinearMap) j =
      if j = i then -e.dualBasis.repr x j else e.dualBasis.repr x j := by
  have ht : f.ofSubalgebras H H hh (e j) = if j = i then -e j else e j := by
    apply Subtype.ext
    change f (e j).val = _
    rw [hf]
    split <;> rfl
  simp only [Basis.dualBasis_repr,LinearMap.comp_apply]
  change x (f.ofSubalgebras H H hh (e j)) = _
  rw [ht]
  split <;> simp

end ClassicalFPP.OrthogonalReflection
