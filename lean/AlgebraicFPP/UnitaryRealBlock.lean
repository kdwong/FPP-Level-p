import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.UnitaryBlockTranslation
import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import ClassicalFPP.SectionTenRealDescent
import ClassicalFPP.UnitaryBlockCharacters

/-! Real coordinates of the compact Levi of a unitary block datum. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}

/-- Standard block data admit compact Levi coordinates over the reals
with connected complexification. -/
theorem IsStandard.real_coordinates (h : C.IsStandard) (hd : d.IsValid) :
    ∃ (B D : Type) (b : CommRing B) (e : CommRing D)
      (_ : @HopfAlgebra ℝ B _ b.toSemiring) (_ : @HopfAlgebra ℂ D _ e.toSemiring)
      (_ : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D),
      ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1 := by
  obtain ⟨B,D,_,_,_,_,Q,_⟩ := (h.2.2 d hd).2.2
  let W := Q.leviPairPresentation
  letI := W.pair.group.finiteType
  letI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective W.coord.symm.toAlgEquiv.toAlgHom W.coord.symm.surjective
  obtain ⟨B₀,_,_,⟨a⟩⟩ := Q.realLevi.exists_real_form
  exact ⟨B₀,D,_,_,_,_,Q.transportLeviCoordinates a.symm,(Q.transportLeviCoordinates a.symm).connected⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
