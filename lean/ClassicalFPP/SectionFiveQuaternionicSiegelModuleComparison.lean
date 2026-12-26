import ClassicalFPP.SectionFiveQuaternionicSiegelPairComparison
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.RetainedAdjointHarishChandraTransport

/-! Transport of the actual quaternionic Siegel Levi module to the standard unitary pair. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelModuleComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "U" => originalQuaternionicSiegelPair p q
local notation "M" => compactUnitaryMatrixPair p q
local notation "V" => Fin (p + q) → ℂ
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : LieRing (quaternionicSiegelComplexLie p q) := inferInstance
private local instance : LieAlgebra ℂ (quaternionicSiegelComplexLie p q) := inferInstance

theorem compactUnitaryMatrixPair_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ S) (x : UnitaryMatrixLie p q) :
    LinearMap.tensorComponent (tangentFunctional S D) ((M).adjoint.coact x) =
      ⁅(M).inclusion D, x⁆ := by
  let c := compactUnitaryDefiningRepresentation p q
  let d := homComodule c c (compactUnitaryFactor_pointsSeparate p q)
  let e := (Matrix.toLinAlgEquiv' : UnitaryMatrixLie p q ≃ₐ[ℂ] Module.End ℂ V)
  letI := c
  letI := d
  letI := (M).adjoint
  have he := differential_natural D (transportHom d e.toLinearEquiv) x
  have hi : e ((M).inclusion D) = (coactComponent (tangentFunctional S D) : Module.End ℂ V) :=
    Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _
  have hb : e ⁅(M).inclusion D, x⁆ =
      ⁅(coactComponent (tangentFunctional S D) : Module.End ℂ V), e x⁆ :=
    (e.toLieEquiv.map_lie _ _).trans (congrArg (fun y : Module.End ℂ V ↦ ⁅y, e x⁆) hi)
  apply e.injective
  have hd : coactComponent (tangentFunctional S D) (e x) =
      ⁅(coactComponent (tangentFunctional S D) : Module.End ℂ V), e x⁆ := by
    apply LinearMap.ext
    intro v
    exact rationalEndomorphism_differential c (compactUnitaryFactor_pointsSeparate p q) D (e x) v
  exact he.symm.trans (hd.trans hb.symm)

theorem quaternionicSiegelPair_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ S) (x : quaternionicSiegelComplexLie p q) :
    LinearMap.tensorComponent (tangentFunctional S D) ((U).adjoint.coact x) =
      ⁅(U).inclusion D, x⁆ := by
  let e := quaternionicSiegelMatrixCoordinates p q
  letI := (M).adjoint
  letI := (U).adjoint
  have he := differential_natural D (transportHom (M).adjoint e.toLinearEquiv) x
  have hi : e ((U).inclusion D) = (M).inclusion D := e.apply_symm_apply _
  apply e.injective
  exact he.symm.trans ((compactUnitaryMatrixPair_adjoint_differential p q D (e x)).trans
    ((congrArg (fun y ↦ ⁅y, e x⁆) hi).symm.trans (e.map_lie _ _).symm))

theorem quaternionicSiegelUnitaryTangent_finite :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) := by
  let f := (φ).toBialgHom.comp (quaternionicSiegelCompactLeviRestriction p q).hom
  have hf : Function.Surjective f := (φ).surjective.comp
    (quaternionicLieCentralizerRestriction_surjective p q (quaternionicSiegelGrading p q).val)
  have hi := coordinateTangentMap_injective_of_surjective f hf
  exact Module.Finite.of_injective
    ((originalQuaternionicSymplecticCartanPair p q).inclusion.toLinearMap.comp
      (coordinateTangentMap f).toLinearMap)
    ((originalQuaternionicSymplecticCartanPair p q).injective_inclusion.comp hi)

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β hα hβ i₀

/-- Adjoint compatibility follows from the established tangent square and connectedness. -/
theorem quaternionicSiegelPairComparison_adjoint (k : S →ₐ[ℂ] ℂ)
    (x : quaternionicSiegelComplexLie p q) :
    (J) (atPoint k (U).adjoint x) =
      atPoint (k.comp (φ).toBialgHom.toAlgHom) (Q).leviPair.adjoint ((J) x) := by
  letI := quaternionicSiegelUnitaryTangent_finite p q
  exact pairCoordinate_adjoint_of_connected (Q).leviPair (U) (φ).toBialgHom (J).toLieHom
    (compactUnitaryFactor_pointsSeparate p q)
    (compactLeviComplexCoordinate_connected (p + q) (compactFactorSignedLevel p q 1))
    (Q).levi_adjoint_differential (quaternionicSiegelPair_adjoint_differential p q)
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀) k x

/-- The actual selected Levi representation, regarded as a standard unitary-pair representation. -/
@[instance_reducible] def quaternionicSiegelUnitaryModule (Z : GKModule.{0} (Q).leviPair) :
    GKModule.{0} U :=
  pairCoordinateTransport (Q).leviPair (U) (φ).toBialgHom (J).toLieHom
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀)
    (quaternionicSiegelPairComparison_adjoint p q α β hα hβ i₀)
    (compactUnitaryFactor_pointsSeparate p q) Z

theorem quaternionicSiegelUnitaryModule_irreducible
    (Z : GKModule.{0} (Q).leviPair) (hZ : Z.IsIrreducible) :
    (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z).IsIrreducible :=
  pairCoordinateTransport_irreducible (Q).leviPair (U) (φ).toBialgHom (J).toLieHom
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀)
    (quaternionicSiegelPairComparison_adjoint p q α β hα hβ i₀)
    (compactUnitaryFactor_pointsSeparate p q) Z hZ (φ).injective (J).surjective

/-- The embedded Lie comparison preserves the original real form, including its centre. -/
theorem quaternionicSiegelLeviLieEquiv_conjugation (x : quaternionicSiegelComplexLie p q) :
    (J) (realLieConjugation (quaternionicSiegelRealLie ε hε) x) =
      ((Q).leviPairConjugation (originalQuaternionicSymplecticCartanPair_real p q)).lie ((J) x) := by
  apply Subtype.ext
  exact (complexificationConjugation_complexificationLieHom
    (quaternionicSiegelRealLie ε hε).incl x).symm

end ClassicalFPP.SectionFive
