import ClassicalFPP.SectionFiveQuaternionicSiegelModuleComparison
import ClassicalFPP.LeviCompactTypeCorestriction
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! The unitary compact types as actual compact types of the original Siegel Levi. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

/-- A standard unitary compact type expressed on the actual Siegel quotient. -/
@[instance_reducible] def quaternionicSiegelLeviType (θ : CompactType (CompactUnitaryFactorAlgebra p q)) :
    LeviCompactType B :=
  (show LeviCompactType S from ⟨θ.dim, θ.action, θ.simple⟩).corestrict
    (φ).symm.toBialgHom.toCoalgHom (φ).symm.injective

/-- The highest-vector tangent equations are preserved by the actual Hopf equivalence. -/
theorem quaternionicSiegelLeviType_differential
    (θ : CompactType (CompactUnitaryFactorAlgebra p q))
    (D : AlgebraicGroupLieAlgebra ℂ B) (v : Fin θ.dim → ℂ) :
    LinearMap.tensorComponent (tangentFunctional B D)
        ((quaternionicSiegelLeviType p q θ).action.coact v) =
      LinearMap.tensorComponent
        (tangentFunctional S (coordinateTangentMap (φ).symm.toBialgHom D))
        (θ.action.coact v) := by
  change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map LinearMap.id (φ).symm.toBialgHom.toCoalgHom.toLinearMap
        (θ.action.coact v)) = _
  exact (LinearMap.tensorComponent_map (tangentFunctional B D) LinearMap.id
    (φ).symm.toBialgHom.toCoalgHom.toLinearMap (θ.action.coact v)).trans
      (congrArg (fun f : S →ₗ[ℂ] ℂ ↦ LinearMap.tensorComponent f (θ.action.coact v))
        (coordinateTangentMap_functional (φ).symm.toBialgHom D).symm)

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀

theorem quaternionicSiegelLeviType_occurs
    (θ : CompactType (CompactUnitaryFactorAlgebra p q)) (Z : Representations.{0} (Q).leviPair) :
    (quaternionicSiegelLeviType p q θ).Occurs Z.coaction ↔
      θ.Occurs (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z).coaction := by
  unfold quaternionicSiegelUnitaryModule
  rw [pairCoordinateTransport_coaction]
  change (quaternionicSiegelLeviType p q θ).Occurs Z.coaction ↔
    (show LeviCompactType S from ⟨θ.dim, θ.action, θ.simple⟩).Occurs
      (corestrictRationalComodule (φ).toBialgHom.toCoalgHom Z.coaction)
  have h := LeviCompactType.occurs_corestrict_iff (φ).symm.toBialgHom.toCoalgHom (φ).symm.injective
      (show LeviCompactType S from ⟨θ.dim, θ.action, θ.simple⟩)
      (corestrictRationalComodule (φ).toBialgHom.toCoalgHom Z.coaction)
  simp only [corestrictRationalComodule_equiv_cancel] at h
  exact h

theorem quaternionicSiegelLeviType_isotypic
    (θ : CompactType (CompactUnitaryFactorAlgebra p q)) (Z : Representations.{0} (Q).leviPair) :
    (quaternionicSiegelLeviType p q θ).isotypic Z.coaction =
      θ.isotypic (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z).coaction := by
  unfold quaternionicSiegelUnitaryModule
  rw [pairCoordinateTransport_coaction]
  change (quaternionicSiegelLeviType p q θ).isotypic Z.coaction =
    (show LeviCompactType S from ⟨θ.dim, θ.action, θ.simple⟩).isotypic
      (corestrictRationalComodule (φ).toBialgHom.toCoalgHom Z.coaction)
  have h := LeviCompactType.isotypic_corestrict (φ).symm.toBialgHom.toCoalgHom (φ).symm.injective
      (show LeviCompactType S from ⟨θ.dim, θ.action, θ.simple⟩)
      (corestrictRationalComodule (φ).toBialgHom.toCoalgHom Z.coaction)
  simp only [corestrictRationalComodule_equiv_cancel] at h
  exact h

end ClassicalFPP.SectionFive
