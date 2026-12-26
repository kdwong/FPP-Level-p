import ClassicalFPP.FiniteCoordinateTensor
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactScalarMap
import ClassicalFPP.SectionFiveQuaternionicCompactLeviEvaluation
import ClassicalFPP.SectionFiveQuaternionicPointSeparation

/-! The existing finite coordinate tensor for the prescribed line and residual symplectic product. -/

noncomputable section
open Matrix Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)

/-- The residual factor followed by the independent rank-one factors. -/
def quaternionicOrdinaryCompactFactorRank : Fin (s + 1) → ℕ := Fin.cases m (fun _ ↦ 1)

def quaternionicOrdinaryCompactFactorAlgebras : Fin (s + 1) → CommAlgCat ℂ :=
  fun i ↦ CommAlgCat.of ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (quaternionicOrdinaryCompactFactorRank s m i))

/-- The prescribed compact product coordinate algebra, using the EXISTING finite tensor construction. -/
abbrev quaternionicOrdinaryPrescribedProductCoordinates :=
  finiteCoordinateTensor (s + 1) (quaternionicOrdinaryCompactFactorAlgebras s m)

local notation "D" => quaternionicOrdinaryPrescribedProductCoordinates s m
local notation "F" => quaternionicOrdinaryCompactFactorAlgebras s m
private local instance : CommRing D := inferInstance
private local instance : Algebra ℂ D := inferInstance
private local instance : Module ℂ D := Algebra.toModule

def quaternionicOrdinaryPrescribedResidualCoordinate :
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra m) →ₐ[ℂ] D :=
  finiteCoordinateTensorInclusion (s + 1) F 0

def quaternionicOrdinaryPrescribedLineCoordinate (i : Fin s) :
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1) →ₐ[ℂ] D :=
  finiteCoordinateTensorInclusion (s + 1) F i.succ

/-- Universal independent symplectic line matrices and the residual symplectic matrix. -/
def quaternionicOrdinaryPrescribedUniversal :
    (Fin s → Matrix.symplecticGroup (Fin 1) D) × Matrix.symplecticGroup (Fin m) D :=
  (fun i ↦ ⟨(toSymplecticBlocks 1 _ (quaternionicCompactUniversal 1).val).map
      (quaternionicOrdinaryPrescribedLineCoordinate s m i),
      SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic 1) _⟩,
    ⟨(toSymplecticBlocks m _ (quaternionicCompactUniversal m).val).map
      (quaternionicOrdinaryPrescribedResidualCoordinate s m),
      SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic m) _⟩)

theorem quaternionicOrdinaryPrescribedProductCoordinates_pointSeparation : AlgebraicPointsSeparate D :=
  finiteCoordinateTensor_pointSeparation (s + 1) F
    (fun i ↦ quaternionicCompactAlgebraicPointsSeparate (quaternionicOrdinaryCompactFactorRank s m i))

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Evaluation of the finite tensor coordinates on any independent product point. -/
def quaternionicOrdinaryPrescribedProductEval
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) : D →ₐ[ℂ] R :=
  finiteCoordinateTensorLift (s + 1) F
    (Fin.cases (quaternionicCompactComplexEval m g.2) (fun i ↦ quaternionicCompactComplexEval 1 (g.1 i)))

theorem quaternionicOrdinaryPrescribedProductEval_line
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) (i : Fin s) :
    (quaternionicOrdinaryPrescribedProductEval s m g).comp (quaternionicOrdinaryPrescribedLineCoordinate s m i) =
      quaternionicCompactComplexEval 1 (g.1 i) :=
  finiteCoordinateTensorLift_inclusion (s + 1) F _ i.succ

theorem quaternionicOrdinaryPrescribedProductEval_residual
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    (quaternionicOrdinaryPrescribedProductEval s m g).comp (quaternionicOrdinaryPrescribedResidualCoordinate s m) =
      quaternionicCompactComplexEval m g.2 :=
  finiteCoordinateTensorLift_inclusion (s + 1) F _ 0

theorem quaternionicOrdinaryPrescribedProductEval_universal
    (g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R) :
    quaternionicOrdinaryCompactProductScalarMap s m
      (quaternionicOrdinaryPrescribedProductEval s m g).toRingHom
      (quaternionicOrdinaryPrescribedUniversal s m) = g := by
  apply Prod.ext
  · funext i
    apply Subtype.ext
    change toSymplecticBlocks 1 R ((quaternionicCompactUniversal 1).val.map
      ((quaternionicOrdinaryPrescribedProductEval s m g).comp (quaternionicOrdinaryPrescribedLineCoordinate s m i))) = _
    rw [quaternionicOrdinaryPrescribedProductEval_line]
    exact quaternionicCompactComplexEval_matrix 1 (g.1 i)
  · apply Subtype.ext
    change toSymplecticBlocks m R ((quaternionicCompactUniversal m).val.map
      ((quaternionicOrdinaryPrescribedProductEval s m g).comp (quaternionicOrdinaryPrescribedResidualCoordinate s m))) = _
    rw [quaternionicOrdinaryPrescribedProductEval_residual]
    exact quaternionicCompactComplexEval_matrix m g.2

end ClassicalFPP.SectionFive
