import AlgebraicFPP.CharacterEigenIso
import AlgebraicFPP.CompactLineOccurrence
import AlgebraicFPP.Coordinates

/-! Uniqueness in the category of Harish-Chandra modules. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {M J : HC.{0} R.pair} {μ : CompactType A}
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ k v, b (R.action μ.action k v) = R.point k (η : ℂ ⊗[ℝ] A) * b v)

local notation "Z" => inCoordinates R J
local notation "A₁" => ℂ ⊗[ℝ] A

include hb in
/-- A simple Harish-Chandra module containing the specified character
is unique at its infinitesimal character when the center controls the
action on that line. -/
theorem iso_of_occurring_character [FiniteDimensional ℂ g]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (hc : CentralModuloCharacter P.inclusion
      (fun D ↦ tangentFunctional (ℂ ⊗[ℝ] A) D (η : A₁)))
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hM : Simple M) (hJ : Simple J)
    (hχM : HasInfinitesimalCharacter M.obj.lieAction χ)
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction χ)
    (hm : μ.Occurs (inCoordinates R M).coaction)
    (hj : μ.Occurs (inCoordinates R J).coaction) :
    Nonempty (M ≅ J) := by
  obtain ⟨x,hx,hx'⟩ := eigenvector_of_contains μ.action b η hb (inCoordinates R M)
    ((μ.occurs_iff_containsType (inCoordinates R M)).mp hm)
  obtain ⟨y,hy,hy'⟩ := eigenvector_of_contains μ.action b η hb (inCoordinates R J)
    ((μ.occurs_iff_containsType (inCoordinates R J)).mp hj)
  obtain ⟨e⟩ := iso_of_character_vectors μ.action b η hb ha hc (inCoordinates R M)
    (inCoordinates R J) ((inCoordinates_simple R M).mp hM) ((inCoordinates_simple R J).mp hJ)
    hχM hχJ x y hx hy hx' hy'
  exact ⟨ObjectProperty.isoMk _ (X := M) (Y := J) e⟩

end ABPTV

end ClassicalFPP
