import AlgebraicFPP.Symplectic.ChamberAlignment
import AlgebraicFPP.ChamberParameter
import ClassicalFPP.DominantCharacter

/-! The dominant real parameter and the fundamental parallelepiped
are determined by the character of the enveloping centre. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C J : PositiveCartan g} {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]

/-- In any positive Cartan the same real character has exactly one
dominant real parameter. -/
theorem existsUnique_dominantParameter (J : PositiveCartan g) (Λ : C.DominantRealParameter) :
    ∃! ν : J.DominantRealParameter, ν.centralCharacter = Λ.centralCharacter := by
  obtain ⟨c⟩ := C.chamber_conjugacy J
  exact ⟨c.parameter Λ, c.character Λ,
    fun ν hν ↦ dominantRealCharacter_unique (hν.trans (c.character Λ).symm)⟩

/-- The condition of lying outside the fundamental parallelepiped
is independent of the choice of positive Cartan. -/
theorem outside_iff_of_same_character {Λ : C.DominantRealParameter}
    {ν : J.DominantRealParameter} (h : ν.centralCharacter = Λ.centralCharacter) :
    ν.OutsideFPP ↔ Λ.OutsideFPP := by
  obtain ⟨c⟩ := C.chamber_conjugacy J
  have eq : ν = c.parameter Λ := dominantRealCharacter_unique (h.trans (c.character Λ).symm)
  rw [eq, c.outside_iff]

/-- Any two dominant real parameters of a nonzero module give the same
test for membership in the fundamental parallelepiped. -/
theorem outside_iff_of_module {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {Λ : C.DominantRealParameter} {ν : J.DominantRealParameter}
    (hΛ : HasInfinitesimalCharacter d Λ.centralCharacter)
    (hν : HasInfinitesimalCharacter d ν.centralCharacter) :
    ν.OutsideFPP ↔ Λ.OutsideFPP := by
  apply outside_iff_of_same_character
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hν z v).symm.trans (hΛ z v))

end ClassicalFPP.PositiveCartan
