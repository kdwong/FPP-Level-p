import ClassicalFPP.SectionFourAmbientInductionCharacter
import ClassicalFPP.SectionFourPairDeterminantCharacter

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The character constructed from the original defining representation
has the exact trace differential and full determinant at every point. -/
theorem unitaryDefiningDeterminant_character
    (E : Representations.{u} P) [FiniteDimensional ℂ E.V]
    (b : Module.Basis (Fin (p + q)) ℂ E.V)
    (hlie : ∀ x, LinearMap.toMatrix b b (E.action x) = C.lie x)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      LinearMap.toMatrix b b (atPoint f E.coaction) = C.compactCoordinateMatrix.map f)
    (n : ℕ) :
    (∀ x, (pairDeterminantCharacter E n).differential x = (n : ℂ) * (C.lie x).trace) ∧
      (∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
        f ((pairDeterminantCharacter E n).value : ℂ ⊗[ℝ] A₀) =
          (C.compactCoordinateMatrix.map f).det ^ n) := by
  constructor
  · intro x
    change (n : ℂ) * LinearMap.trace ℂ E.V (E.action x) = (n : ℂ) * (C.lie x).trace
    rw [LinearMap.trace_eq_matrix_trace ℂ b, hlie]
  · intro f
    have hc : f (pairDeterminantCoefficient E) = (atPoint f E.coaction).det := by
      letI := E.coaction
      exact (det_atPoint f E.coaction).symm
    change f (pairDeterminantCoefficient E ^ n) = (C.compactCoordinateMatrix.map f).det ^ n
    rw [map_pow, hc, ← LinearMap.det_toMatrix b, hpoint]

/-- An actual ambient defining representation constructs the determinant
twist and all its restrictions. The complete translated inducing datum
selects the twist of the original designated constituent, through the same
principal-series and normalized cohomological induction maps. -/
theorem unitaryDefiningDeterminant_selectedConstituent
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (E : Representations.{u} P) [FiniteDimensional ℂ E.V]
    (b : Module.Basis (Fin (p + q)) ℂ E.V)
    (hlie : ∀ x, LinearMap.toMatrix b b (E.action x) = C.lie x)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      LinearMap.toMatrix b b (atPoint f E.coaction) = C.compactCoordinateMatrix.map f)
    (X : Representations.{u} P) (hX : Q.Selects X) (n : ℕ) :
    (translateUnitaryInductionCoordinates Q (n : ℤ)).Selects
      (pairCharacterTwist (pairDeterminantCharacter E n) X) := by
  obtain ⟨ht, hp⟩ := unitaryDefiningDeterminant_character E b hlie hpoint n
  exact unitaryAmbientDeterminant_selectedConstituent Q hd (pairDeterminantCharacter E n) n ht hp X hX

end ClassicalFPP.SectionFour
