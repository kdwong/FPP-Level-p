import AlgebraicFPP.UnitaryBlockExact

/-! The normalized induced representation in the definition of selection. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

theorem induceBlock_spec (Z : Representations.{0} Q.leviPair) :
    Q.IsCohomologicallyInduced Z (Q.induceBlock Z) :=
  ⟨Q.inflateBlock.obj Z,Q.stage.coinduction.obj (Q.inflateBlock.obj Z),
    Q.inflateBlock_spec Z,Q.stage.isCoinduced _,Q.stage.derived_spec _ _⟩

/-- Selection uses the whole Levi principal series. No irreducibility
of either induction is required. -/
theorem selects_iff_induced {X : Representations.{0} P} :
    Q.Selects X ↔ ∃ Z, Q.IsPrincipalSeries Z ∧
      Representations.IsSubquotient X (Q.induceBlock Z) := by
  refine ⟨Q.selected_subquotient,?_⟩
  rintro ⟨Z,hZ,N,i,q,hi,hq⟩
  exact ⟨Z,Q.induceBlock Z,N,linearMap i,linearMap q,hZ,Q.induceBlock_spec Z,
    morphism_intertwines i,morphism_intertwines q,hi,hq⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
