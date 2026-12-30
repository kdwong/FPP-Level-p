import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourUnitaryCartanDeterminant
import ClassicalFPP.SectionFourPairDeterminantCharacter

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The determinant character is constructed from an actual defining pair
module. Its matrix action identifies the complete translated Borel inducing
module, with no assumed character multiplier or nonvanishing assertion. -/
theorem unitaryDefiningDeterminant_hasInducingCharacter
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (E : Representations.{u} Q.borelPair) [hE : FiniteDimensional ℂ E.V]
    (b : Module.Basis (Fin (p + q)) ℂ E.V)
    (hlie : ∀ X : Q.borel, LinearMap.toMatrix b b (E.action X) =
      (Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * C.lie (X : g) *
        (Q.splitBasis : UnitaryMatrixLie p q))
    (hpoint : ∀ k : D →ₐ[ℂ] ℂ, LinearMap.toMatrix b b (atPoint k E.coaction) =
      (C.splitCompactMatrix Q.splitBasis).map
        (k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom))
    (W : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W) (n : ℕ) :
    (translateUnitaryInductionCoordinates Q (n : ℤ)).HasInducingCharacter
      (pairCharacterTwist (@pairDeterminantCharacter D Q.borel _ _ _ _ Q.borelPair _ E hE n) W) := by
  apply translateUnitaryInduction_hasInducingCharacter Q (n : ℤ) W hW
    (@pairDeterminantCharacter D Q.borel _ _ _ _ Q.borelPair _ E hE n)
  · intro X
    change (n : ℂ) * LinearMap.trace ℂ E.V (E.action X) =
      ((n : ℤ) : ℂ) * (C.lie (X : g)).trace
    rw [LinearMap.trace_eq_matrix_trace ℂ b, hlie, unitarySplitBasis_trace, Int.cast_natCast]
  · intro k
    have hc : k (pairDeterminantCoefficient E) = (atPoint k E.coaction).det := by
      letI := E.coaction
      exact (det_atPoint k E.coaction).symm
    change k (pairDeterminantCoefficient E ^ n) = unitaryCompactTranslationCharacter Q (n : ℤ) k
    rw [map_pow, hc, ← LinearMap.det_toMatrix b, hpoint,
      unitaryCompactTranslationCharacter_eq_det Q hd, zpow_natCast]
  · exact fun k i ↦ unitaryInducingCartanCoordinate_ne_zero C Q k i

end ClassicalFPP.SectionFour
