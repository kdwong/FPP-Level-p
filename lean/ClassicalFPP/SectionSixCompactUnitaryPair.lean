import AlgebraicFPP.Symplectic.EndomorphismPair
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionFourTangentDualNumbers
import ClassicalFPP.SectionFourRationalTangentComplexification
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

def compactUnitaryMatrixPair : GKCoordinates B M where
  inclusion :=
    letI := compactUnitaryDefiningRepresentation p q
    (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] M).toLieEquiv.toLieHom.comp
      (RationalComodule.lieAction V : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V)
  adjoint := compactUnitaryAdjointCoaction p q

open SectionFour TauCeti.GeneralLinear

/-- In the defining basis restriction to the two general linear blocks
is a closed immersion and hence faithful on tangent vectors. -/
theorem compactUnitaryMatrixPair_tangent_injective :
    Function.Injective (compactUnitaryMatrixPair p q).inclusion := by
  let r := compactUnitaryFactorRestriction p q
  have hs : Function.Surjective r := compactLeviGeneralLinearRestriction_surjective _ _
  have hm (D : AlgebraicGroupLieAlgebra ℂ B) (i j : Fin (p + q)) :
      (compactUnitaryMatrixPair p q).inclusion D i j =
        tangentFunctional B D (r (genericMatrix ℂ (p + q) i j)) := by
    have h := (rationalDefiningDifferentialMatrix_eq
      (compactUnitaryDefiningRepresentation p q) D).symm
    have hc := (compactUnitaryDefiningRepresentation_coefficients p q).trans
      (compactUnitaryFactorRestriction_matrix p q).symm
    exact congrArg (fun T ↦ T i j)
      (h.trans (congrArg (fun T ↦ T.map (tangentFunctional B D)) hc))
  intro D E h
  have he : (tangentDualNumberPoint D).comp r.toAlgHom =
      (tangentDualNumberPoint E).comp r.toAlgHom := by
    apply coordinateHopfAlgebra_algHom_ext ℂ (p + q)
    intro i j
    apply TrivSqZeroExt.ext
    · rfl
    · exact (hm D i j).symm.trans
        ((congrArg (fun T : M ↦ T i j) h).trans (hm E i j))
  apply algebraicTangent_ext
  intro b
  obtain ⟨x,rfl⟩ := hs b
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he x)

instance (priority := 100) compactUnitaryMatrixPresentation :
    (compactUnitaryMatrixPair p q).Presentation := by
  letI : Algebra.FiniteType ℂ B :=
    compactLeviComplexCoordinate_finiteType (p + q) (compactFactorSignedLevel p q 1)
  let c := compactUnitaryDefiningRepresentation p q
  let d := homComodule c c (compactUnitaryFactor_pointsSeparate p q)
  let e : M ≃ₐ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'
  letI := d
  letI := transport d e.toLinearEquiv
  exact ABPTV.endomorphismPresentation (compactUnitaryMatrixPair p q) c
    (compactUnitaryFactor_pointsSeparate p q) e.toLieEquiv
    (compactUnitaryMatrixPair_tangent_injective p q)
    (compactLevi_isLinearlyReductive_algebraic (p + q) (compactFactorSignedLevel p q 1))
    (fun D ↦ Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _)
    (transportHom d e.toLinearEquiv).map_coact

def compactUnitaryDefiningGKModule : Representations (compactUnitaryMatrixPair p q) :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) ((Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom) (compactUnitaryDefiningRepresentation p q) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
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

@[simp] theorem compactUnitaryDefiningGKModule_coaction :
    (compactUnitaryDefiningGKModule p q).coaction = compactUnitaryDefiningRepresentation p q := by
  unfold compactUnitaryDefiningGKModule
  rw [Representations.coaction_ofCoefficients]

instance compactUnitaryDefiningGKModule_finite :
    FiniteDimensional ℂ (compactUnitaryDefiningGKModule p q).V :=
  inferInstanceAs (FiniteDimensional ℂ V)

theorem compactUnitaryDefiningGKModule_action (T : M) :
    LinearMap.toMatrixAlgEquiv' ((compactUnitaryDefiningGKModule p q).action T) = T :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem compactUnitaryDefiningGKModule_compact (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (compactUnitaryDefiningGKModule p q).coaction) =
      (compactUnitaryFactorUniversal p q).val.map f := by
  rw [compactUnitaryDefiningGKModule_coaction]
  exact compactUnitaryDefiningRepresentation_point p q f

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
