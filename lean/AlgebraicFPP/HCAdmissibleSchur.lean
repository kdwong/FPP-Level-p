import ClassicalFPP.AdmissibleSchur
import AlgebraicFPP.HCForms

noncomputable section
universe u

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

open Representations RationalComodule

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (X : Langlands.HarishChandra.HC.{u} ρX.pair)

/- The original formulations include separation by complex points and,
in the second statement, a specified occurring type. The general
commutant theorem only needs the multiplicities supplied by X. -/
variable (hX : (inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
include hX hB

/-- Every endomorphism of an irreducible admissible Harish–Chandra module is scalar. -/
theorem endomorphism_scalar
    (f : inCoordinates (P := P.pairCoordinates) ρX X ⟶ inCoordinates (P := P.pairCoordinates) ρX X) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id :=
  hX.scalar (X.obj.isHC_iff.mp X.property).2.1 f

variable (τ : CompactType A₀) (hτ : τ.Occurs (inCoordinates (P := P.pairCoordinates) ρX X).coaction)

include hτ in
/-- The same statement with a specified occurring compact type. -/
theorem endomorphism_scalar_of_occurring_type
    (f : inCoordinates (P := P.pairCoordinates) ρX X ⟶ inCoordinates (P := P.pairCoordinates) ρX X) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id :=
  endomorphism_scalar X hX hB f

end ClassicalFPP.ABPTV
