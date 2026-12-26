import ClassicalFPP.SectionSixCompactUnitaryDefining
import ClassicalFPP.SectionFourCompactFactorSeparation
import ClassicalFPP.SectionFourHomDifferential
import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! The actual rational compact unitary pair and its defining determinant characters. -/

noncomputable section
open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] L
local notation "V" => Fin (p + q) → ℂ
local notation "M" => Matrix (Fin (p + q)) (Fin (p + q)) ℂ

theorem compactUnitaryFactor_pointsSeparate : AlgebraicPointsSeparate B :=
  SectionFour.compactFactorAlgebraicPointsSeparate p q 1 (by norm_num)

def compactUnitaryAdjointCoaction : TauCeti.Comodule ℂ B M :=
  transport
    (homComodule (compactUnitaryDefiningRepresentation p q) (compactUnitaryDefiningRepresentation p q)
      (compactUnitaryFactor_pointsSeparate p q))
    (Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLinearEquiv

def compactUnitaryMatrixPair : PairCoordinates B M where
  inclusion :=
    letI := compactUnitaryDefiningRepresentation p q
    (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] M).toLieEquiv.toLieHom.comp
      (RationalComodule.lieAction V : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V)
  adjoint := compactUnitaryAdjointCoaction p q

def compactUnitaryDefiningGKModule : GKModule (compactUnitaryMatrixPair p q) where
  «V» := ModuleCat.of ℂ V
  action := (Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom
  coaction := compactUnitaryDefiningRepresentation p q
  compatible := by
    refine (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · letI := compactUnitaryDefiningRepresentation p q
      intro D
      change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
        ((RationalComodule.lieAction V : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V) D)) = _
      exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _
    · let E := compactUnitaryDefiningRepresentation p q
      let h := compactUnitaryFactor_pointsSeparate p q
      let c := homComodule E E h
      let e := (Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLinearEquiv
      letI := E
      letI := c
      letI := compactUnitaryAdjointCoaction p q
      letI := tensor ℂ B (Module.End ℂ V) V
      letI := tensor ℂ B M V
      let F := (SectionFour.rationalEndomorphismEvaluation E h).comp
        (Hom.tensorMap (transportHom c e) (Hom.id ℂ B V))
      refine ⟨F, ?_⟩
      apply TensorProduct.ext'
      intro X v
      rfl

instance compactUnitaryDefiningGKModule_finite :
    FiniteDimensional ℂ (compactUnitaryDefiningGKModule p q).V :=
  inferInstanceAs (FiniteDimensional ℂ V)

theorem compactUnitaryDefiningGKModule_action (T : M) :
    LinearMap.toMatrixAlgEquiv' ((compactUnitaryDefiningGKModule p q).action T) = T :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem compactUnitaryDefiningGKModule_compact (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (compactUnitaryDefiningGKModule p q).coaction) =
      (compactUnitaryFactorUniversal p q).val.map f :=
  compactUnitaryDefiningRepresentation_point p q f

theorem compactUnitaryDeterminant_differential (n : ℕ) (T : M) :
    (pairDeterminantCharacter (compactUnitaryDefiningGKModule p q) n).differential T =
      (n : ℂ) * T.trace := by
  change (n : ℂ) * LinearMap.trace ℂ V ((compactUnitaryDefiningGKModule p q).action T) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (p + q)))]
  change (n : ℂ) * (LinearMap.toMatrixAlgEquiv'
    ((compactUnitaryDefiningGKModule p q).action T)).trace = _
  rw [compactUnitaryDefiningGKModule_action]

theorem compactUnitaryDeterminant_point (n : ℕ) (f : B →ₐ[ℂ] ℂ) :
    f ((pairDeterminantCharacter (compactUnitaryDefiningGKModule p q) n).value : B) =
      ((compactUnitaryFactorUniversal p q).val.map f).det ^ n := by
  let E := compactUnitaryDefiningGKModule p q
  have hc : f (pairDeterminantCoefficient E) = (atPoint f E.coaction).det := by
    letI := E.coaction
    exact (det_atPoint f E.coaction).symm
  change f (pairDeterminantCoefficient E ^ n) = _
  have hd : (atPoint f E.coaction).det = ((compactUnitaryFactorUniversal p q).val.map f).det := by
    let b : Basis (Fin (p + q)) ℂ E.V := Pi.basisFun ℂ (Fin (p + q))
    rw [← LinearMap.det_toMatrix b]
    change (LinearMap.toMatrixAlgEquiv' (atPoint f E.coaction)).det = _
    rw [compactUnitaryDefiningGKModule_compact]
  rw [map_pow, hc, hd]

end ClassicalFPP.SectionSix
