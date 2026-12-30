import AlgebraicFPP.StandardExistence
import AlgebraicFPP.Symplectic.UnitaryChangeInduction

/-! Existence of induction coordinates in an arbitrary realization of the matrix pair. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- The two pairs for induction exist in any realization of the
matrix coordinates. The original real coefficient algebra need not
be the algebra used to construct the compact reference group. -/
theorem induction_coordinates (D : UnitaryMatrixCoordinates F) (hn : 0 < p + q)
    (hd : d.IsValid) : D.HasInductionCoordinates d := by
  obtain ⟨A',g',r',h',l',a',P',R',F',C',hs⟩ := unitary_realizations p q hn
  have hx : C'.InInducedSeries d (F'.representation d) := (hs.2.2 d hd).2.2
  exact HasInductionCoordinates.of_induced (C'.change_series D hx)

/-- Compact types and tangent representations can be fixed before
selecting the family in any prescribed matrix coordinates. -/
theorem standard_in_coordinates (hn : 0 < p + q) (hc : C.HasStandardCompactTypes)
    (ht : C.HasStandardTangentRepresentations) :
    ∃ (G : UnitarySignatureContext P p q) (D : UnitaryMatrixCoordinates G),
      D.compact = C.compact ∧ D.lie = C.lie ∧ G.conjugation = F.conjugation ∧ D.IsStandard :=
  standard_of_induction_coordinates hc ht (fun _ hd ↦ C.induction_coordinates hn hd)

end UnitaryMatrixCoordinates

end ClassicalFPP
