import ClassicalFPP.SectionFourCentralOrdinaryPlanePair
import ClassicalFPP.SectionFourPlaneDiscreteBorelFunctional
import ClassicalFPP.SectionFourPlaneDiscreteRationalLowestCharacter

/-! The lowest coefficient functional on the actual ordinary-Levi
discrete plane, retaining the full compact coordinate algebra. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "L" => centralOrdinaryFiberLieAlgebras s hs

/-- The actual ordinary-Levi action has the required lowest
coefficient on the preimage of the upper triangular plane subalgebra. -/
theorem centralOrdinaryDiscretePlaneModule_lowest_functional_lie
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) (X : L)
    (hX : planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq X) 1 0 = 0) :
    planeDiscreteLowestFunctional.comp
        ((centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).action X) =
      ((k : ℂ) * planeIsotropicLieMatrix
        (centralOrdinaryDerivedPlaneProjection s hs q hq X) 0 0) • planeDiscreteLowestFunctional :=
  planeDiscreteLowestFunctional_upper_triangular k _ hX

/-- Restriction of the actual compact coaction gives the exact
positive diagonal character on the lowest coefficient functional. -/
theorem centralOrdinaryDiscretePlaneModule_lowest_functional_compact
    {C : Type*} [CommRing C] [Algebra ℂ C]
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k)
    (r : B →ₐ[ℂ] C)
    (hr : r (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
      (planeOrthogonalGenericMatrix 0 1)) = 0) :
    (TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap).comp
        (centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).coact =
      ((TensorProduct.mk ℂ ℂ C).flip
        (r (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
          (planeOrthogonalGenericMatrix 0 0)) ^ k)).comp planeDiscreteLowestFunctional := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  have h := planeDiscreteLowestFunctional_rational_restriction
    (r.comp f.toAlgHom) hr k hk
  unfold Representations.coact centralOrdinaryDiscretePlaneModule
  rw [projectedModule_coaction, planeDiscreteRationalModule_coaction]
  change (TensorProduct.map planeDiscreteLowestFunctional r.toLinearMap).comp
      ((TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap).comp
        (planeDiscreteRationalCompactCoact k)) = _
  rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp]
  exact h

end ClassicalFPP.SectionFour
