import ClassicalFPP.OrdinaryCompactOccurrence
import ClassicalFPP.RationalComoduleHomModule
import AlgebraicFPP.Symplectic.ParameterCompactRestriction
/-! Compact occurrence for a character trivial on the compact Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

variable (χ : PairCharacter N.parabolicData.parabolicPair)

variable (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)

/-- A compact type occurs if and only if it admits a nonzero map to the
inducing representation on restriction to the compact Levi. -/
def ParameterOccurs (Z : Representations.{0} M) (δ : CompactType A₀) : Prop :=
  δ.Occurs (P.ordinaryMember M N χ Z).coaction ↔
    ∃ f : homModule (A := B) (V := Fin δ.dim → ℂ) (W := Z.V)
      (corestrictRationalComodule r.toCoalgHom δ.action) Z.coaction, f ≠ 0

theorem parameter_occurs (hχ : P.TrivialParameterRestriction M N χ)
    (he : P.AllParameterEvaluations M N)
    (hr : N.parabolicData.compact.coordinate = r) :
    ∀ (Z : Representations.{0} M) (δ : CompactType A₀), P.ParameterOccurs M N χ r Z δ := by
  subst r
  intro Z δ
  exact N.parameterEvaluation_nonzero_iff P.preservesBracket χ hχ Z δ.action (he χ Z δ.action)

end ClassicalFPP.CartanPair
