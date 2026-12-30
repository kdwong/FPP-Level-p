import AlgebraicFPP.ParabolicInductionStage

/-! Cohomological realization of the relative induction functor. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace InductionStage
open SectionFour
variable {P : GKCoordinates A g} [R : P.Presentation] (I : InductionStage P B)

/-- The right-derived functor gives cohomology of the termwise
Zuckerman module of an algebraic injective resolution. -/
theorem derived_spec (M : Representations.{0} I.ambientPair) (n : ℕ) :
    IsDerivedZuckerman I.compact.coordinate.toCoalgHom.toLinearMap n M ((I.derived n).obj M) := by
  let r := I.compact.coordinate.toCoalgHom.toLinearMap
  let h := I.ambientPresentation.preservesBracket
  obtain ⟨X,hX⟩ := exists_derived_of_resolution.{0,0,0}
    (P := P) (Q := I.ambientPair) (M := M) R.preservesBracket r
    (M.algebraicInjectiveResolution.{0,0,0} h) n
  obtain ⟨e⟩ := isDerivedZuckerman_nonempty_iso R.preservesBracket h r hX
  obtain ⟨L,N,a,ha,hb,hd⟩ := hX
  exact ⟨L,N,a,ha,hb,hd.of_iso e⟩

end InductionStage

end ClassicalFPP
