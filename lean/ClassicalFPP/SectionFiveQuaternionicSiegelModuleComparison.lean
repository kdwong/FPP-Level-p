import AlgebraicFPP.Symplectic.QuaternionicLevis
import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFiveQuaternionicSiegelPairComparison
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.RetainedAdjointHarishChandraTransport

/-! Transport of the actual quaternionic Siegel Levi module to the standard unitary pair. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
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
      ⁅(M).inclusion D, x⁆ :=
  (compactUnitaryMatrixPresentation p q).adjoint_differential D x

theorem quaternionicSiegelPair_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ S) (x : quaternionicSiegelComplexLie p q) :
    LinearMap.tensorComponent (tangentFunctional S D) ((U).adjoint.coact x) =
      ⁅(U).inclusion D, x⁆ :=
  (inferInstance : (U).Presentation).adjoint_differential D x

theorem quaternionicSiegelUnitaryTangent_finite :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) :=
  Module.Finite.of_injective (M).inclusion.toLinearMap
    (compactUnitaryMatrixPair_tangent_injective p q)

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
@[instance_reducible] def quaternionicSiegelUnitaryModule (Z : Representations.{0} (Q).leviPair) :
    Representations.{0} U :=
  pairCoordinateTransport (Q).leviPair (U) (φ).toBialgHom (J).toLieHom
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀)
    (quaternionicSiegelPairComparison_adjoint p q α β hα hβ i₀)
    (compactUnitaryFactor_pointsSeparate p q) Z

theorem quaternionicSiegelUnitaryModule_irreducible
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible) :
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
