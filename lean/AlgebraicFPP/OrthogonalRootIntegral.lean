import SharedGK.Modules.Basic
import ClassicalFPP.PairedRowCoordinates

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSix

/-- Each root of type B or D takes integral values on all standard
coordinate directions, in either choice of the last orientation. -/
theorem orthogonal_root_integral {J V : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] (E : Type*) (b : Basis J ℂ V)
    {α : Dual ℂ V} (h : α ∈ compactRowCoordinateRoots E b.dualBasis) (i : J) :
    ∃ z : ℤ, α (b i) = (z : ℂ) := by
  let S := (Int.castRingHom ℂ).range
  have hb (j : J) : b.dualBasis j (b i) ∈ S := by
    rw [b.dualBasis_apply_self]
    split
    · exact S.one_mem
    · exact S.zero_mem
  have ha : α (b i) ∈ S := by
    rcases h.2 with ⟨_,j,rfl|rfl⟩ | ⟨j,k,_,rfl|rfl|rfl⟩
    · exact hb j
    · exact S.neg_mem (hb j)
    · exact S.sub_mem (hb j) (hb k)
    · exact S.add_mem (hb j) (hb k)
    · exact S.neg_mem (S.add_mem (hb j) (hb k))
  obtain ⟨z,hz⟩ := ha
  exact ⟨z,hz.symm⟩

end ClassicalFPP.SectionSix
