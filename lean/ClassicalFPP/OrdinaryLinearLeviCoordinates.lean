import ClassicalFPP.OrdinaryDiscretePlaneTensor
import ClassicalFPP.SectionFourPlaneIsotropicBasis
import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix
import ClassicalFPP.MatrixScalarExtension

/-! A genuine linear Levi presentation by real general linear factors
of dimensions one and two, with the entire compact group retained. -/

noncomputable section

open Matrix Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {O g Q : Type u} [CommRing O] [HopfAlgebra ℝ O]
  [LieRing g] [LieAlgebra ℂ g] [Fintype Q] [DecidableEq Q]
  (F : Q → Type u) [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]

abbrev LinearLeviPlaneIndices := {q : Q // Fintype.card (F q) = 2}

local notation "B" => ℂ ⊗[ℝ] O
local notation "L" => ∀ q, Matrix (F q) (F q) ℂ
local notation "I" => LinearLeviPlaneIndices F

/-- The presentation includes a Lie equivalence, universal compact
matrices, and a bijection on points over EVERY real coefficient algebra.
It therefore specifies the full compact algebraic group, including
components, rather than only its tangent algebra or complex points. -/
structure LinearLeviCoordinates (P : PairCoordinates B g) where
  dimensions : ∀ q, Fintype.card (F q) = 1 ∨ Fintype.card (F q) = 2
  planeIndex : ∀ q : I, Fin 2 ≃ F q.val
  lieEquiv : g ≃ₗ⁅ℂ⁆ L
  matrix : ∀ q, Matrix (F q) (F q) O
  points : ∀ (A : Type u) [CommRing A] [Algebra ℝ A],
    (O →ₐ[ℝ] A) ≃ (∀ q, Matrix.orthogonalGroup (F q) A)
  points_matrix : ∀ (A : Type u) [CommRing A] [Algebra ℝ A]
      (p : O →ₐ[ℝ] A) q,
    (matrix q).map p = (points A p q).val
  inclusion : ∀ D q,
    lieEquiv (P.inclusion D) q = ((matrix q).map
      (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)).map (tangentFunctional B D)
  adjoint : ∀ X q,
    matrixScalarExtension ((LinearMap.proj q).comp lieEquiv.toLinearMap)
      (P.adjoint.coact X) =
      ((matrix q).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)) *
        (lieEquiv X q).map (algebraMap ℂ B) *
        ((matrix q).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)).transpose
  compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B
  compact_matrix : ∀ q,
    planeOrthogonalGenericMatrix.map (compact q) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) *
        (((matrix q.val).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] B)).submatrix
          (planeIndex q) (planeIndex q)) *
        planeIsotropicChange.map (algebraMap ℂ B)

namespace LinearLeviCoordinates

/-- The genuine traceless projection on a paired general linear factor,
in the ordered real frame used by the established discrete plane. -/
def plane (R : PairCoordinates (ℂ ⊗[ℝ] O) g)
    (C : LinearLeviCoordinates (O := O) F R) (q : I) : g →ₗ⁅ℂ⁆ planeLie :=
  let e : Fin 2 ≃ F q.val := C.planeIndex q
  let ev : L →ₗ⁅ℂ⁆ Matrix (F q.val) (F q.val) ℂ :=
    { toFun := fun X ↦ X q.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  planeTracelessProjection.comp
    ((Matrix.reindexLieEquiv e.symm).toLieHom.comp
      (ev.comp C.lieEquiv.toLieHom))

/-- The positive compact Cartan coefficient on a paired factor. -/
def compactParameter (R : PairCoordinates (ℂ ⊗[ℝ] O) g)
    (C : LinearLeviCoordinates (O := O) F R) (q : I) : g →ₗ[ℂ] ℂ :=
  ((LinearMap.proj 0).comp ((LinearMap.proj 0).comp planeIsotropicLieMatrix)).comp
    (plane F R C q).toLinearMap

end LinearLeviCoordinates
end ClassicalFPP.OrdinaryInduction
