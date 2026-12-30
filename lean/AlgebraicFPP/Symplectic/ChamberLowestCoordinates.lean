import AlgebraicFPP.Symplectic.ChamberBlockOrder
import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.SectionFiveQuaternionicIndependentProductHom
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.PairCoordinateTransport

/-! The lowest compact type has trivial action on the first factor. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

variable {δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)}
    {lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra s)}
    {lowestNegativeCoordinates : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin lowestNegativeType.dim → ℂ)}
    (hLowestNegativeCoordinates : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (u : Fin δ.dim → ℂ), lowestNegativeCoordinates (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) lowestNegativeType.action
            (lowestNegativeCoordinates u))

include hLowestNegativeCoordinates

theorem hLowestNegativeSymplecticCoordinates
    (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
    (B : Matrix.symplecticGroup (Fin s) ℂ) (v : Fin δ.dim → ℂ) :
    lowestNegativeCoordinates ((pointRepresentation δ.action) (complexMatrixPoint s m (A, B)) v) =
      quaternionicCompactSymplecticRepresentation s lowestNegativeType.action B
        (lowestNegativeCoordinates v) := by
  have h := hLowestNegativeCoordinates (complexMatrixPoint s m (A, B)).ofConv v
  have hr : (complexMatrixPoint s m (A, B)).ofConv.comp
        (productCoordinateInr R[s + m] R[s]).toAlgHom = quaternionicCompactComplexEval s B := by
    rw [hComplexMatrixPoint]
    exact quaternionicCompactProductComplexEval_right (s + m) s A B
  rw [hr] at h
  rw [quaternionicCompactSymplecticRepresentation_apply]
  exact h

theorem hLowestPositiveCompactFixed (A : Matrix.symplecticGroup (Fin (s + m)) ℂ)
    (v : Fin δ.dim → ℂ) :
    (pointRepresentation δ.action) (complexMatrixPoint s m (A, 1)) v = v := by
  apply lowestNegativeCoordinates.injective
  exact (hLowestNegativeSymplecticCoordinates (s := s) (m := m) hLowestNegativeCoordinates A 1 v).trans
    (LinearMap.congr_fun (map_one
      (quaternionicCompactSymplecticRepresentation s lowestNegativeType.action))
      (lowestNegativeCoordinates v))

theorem hLowestNegativeDifferential
    (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates) (v : Fin δ.dim → ℂ) :
    letI := δ.action
    lowestNegativeCoordinates
        (TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) v) =
      quaternionicCompactMatrixAction s lowestNegativeType.action
        ((quaternionicCompactProductDefiningLieEquiv (s + m) s) Z).2
        (lowestNegativeCoordinates v) := by
  let r := productCoordinateInr R[s + m] R[s]
  let c := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := globalCoordinates)
    r.toCoalgHom lowestNegativeType.action
  letI := δ.action
  letI := c
  let f : TauCeti.Comodule.Hom ℂ globalCoordinates
      (Fin δ.dim → ℂ) (Fin lowestNegativeType.dim → ℂ) :=
    ⟨lowestNegativeCoordinates.toLinearMap,
     colinear_of_algebraicPoints
       (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
       (c := δ.action) (d := c) lowestNegativeCoordinates.toLinearMap
       (fun p w ↦ (hLowestNegativeCoordinates p w).trans
         (SectionFour.pairCoordinate_corestrict_atPoint r lowestNegativeType.action p
           (lowestNegativeCoordinates w)).symm)⟩
  have hn := ClassicalFPP.RationalComodule.differential_natural Z f v
  have hc := corestrict_coactComponent (C := ℂ ⊗[ℝ] R[s]) (D := globalCoordinates)
    (M := Fin lowestNegativeType.dim → ℂ) r.toCoalgHom lowestNegativeType.action
    (tangentFunctional globalCoordinates Z) (f v)
  let E := quaternionicCompactDefiningLieEquiv s
  have ht := coordinateTangentMap_functional (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) r Z
  have he := E.symm_apply_apply (coordinateTangentMap
    (A := ℂ ⊗[ℝ] R[s]) (B := globalCoordinates) r Z)
  letI := lowestNegativeType.action
  have hd := congrArg (fun l : (ℂ ⊗[ℝ] R[s]) →ₗ[ℂ] ℂ ↦
    TauCeti.Comodule.coactComponent l (f v))
    (ht.symm.trans (congrArg (tangentFunctional (ℂ ⊗[ℝ] R[s])) he.symm))
  exact hn.symm.trans (hc.trans hd)

theorem hLowestPositiveDifferential
    (Z : AlgebraicGroupLieAlgebra ℂ globalCoordinates)
    (hZ : ((quaternionicCompactProductDefiningLieEquiv (s + m) s) Z).2 = 0)
    (v : Fin δ.dim → ℂ) :
    letI := δ.action
    TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates Z) v = 0 := by
  letI := δ.action
  apply lowestNegativeCoordinates.injective
  rw [hLowestNegativeDifferential (s := s) (m := m) hLowestNegativeCoordinates, hZ, map_zero, LinearMap.zero_apply, map_zero]

end ClassicalFPP.SectionFive.Chamber
