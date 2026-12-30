import AlgebraicFPP.Symplectic.HCLines
import AlgebraicFPP.Symplectic.DominantCompactType
import AlgebraicFPP.Symplectic.UnitaryTangents
import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.UnitaryMatrixCoordinates

/-! A fixed choice of compact types and tangent actions for specifying
unitary matrix coordinates on a given algebraic pair. The constant
line only supplies the auxiliary family required by the definition.
No classification assertion is made about that family. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitarySignatureContext

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}

def reference (K : UnitaryCompactCoordinates A p q) (γ : PairConjugation P) :
    UnitarySignatureContext P p q where
  conjugation := γ
  compactType := K.ofHighestWeight
  representation _ := Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)
  harishChandra _ _ := Representations.harishChandra_of_line
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)) (Module.finrank_self ℂ)
  irreducible _ _ := Representations.irreducible_of_line
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)) (Module.finrank_self ℂ)
  tangent := UnitaryPieri.tangents K

end ClassicalFPP.UnitarySignatureContext
