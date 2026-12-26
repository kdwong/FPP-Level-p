import ClassicalFPP.SectionFiveQuaternionicSiegelCompactHopf
import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The tangent square for the actual quaternionic Siegel and unitary pairs. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 150000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelPairComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "L" => quaternionicSiegelGradedLeviPair p q
local notation "r" => quaternionicSiegelCompactLeviRestriction p q
local notation "U" => quaternionicSiegelLeviUniversalMatrix p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicCompactProductMatrix

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Differentiating the actual quotient defining matrix gives the embedded Levi tangent. -/
theorem quaternionicSiegelCompactTangent_matrix (D : AlgebraicGroupLieAlgebra ℂ B) :
    ((E) ((L).inclusion D).val).val = (U).map (tangentFunctional B D) := by
  have h := quaternionicCompactProductDefining_differential p q
    (coordinateTangentMap (r).hom D)
  change ((E) (quaternionicCompactOriginalTangentInclusion p q
    (coordinateTangentMap (r).hom D))).val = _
  have he : ((E) (quaternionicCompactOriginalTangentInclusion p q
      (coordinateTangentMap (r).hom D))).val =
      (quaternionicCompactProductMatrix p q).map
        (tangentFunctional Coord (coordinateTangentMap (r).hom D)) := by
    exact h.symm.trans (congrArg
      (fun M ↦ M.map (tangentFunctional Coord (coordinateTangentMap (r).hom D)))
      (quaternionicCompactProductDefining_coefficients p q))
  refine he.trans ?_
  rw [coordinateTangentMap_functional]
  rfl

/-- The standard unitary tangent inclusion differentiates its defining matrix entries. -/
theorem compactUnitaryMatrixPair_inclusion_entry
    (D : AlgebraicGroupLieAlgebra ℂ S) (i j : Fin (p + q)) :
    (compactUnitaryMatrixPair p q).inclusion D i j =
      tangentFunctional S D ((compactUnitaryFactorUniversal p q).val i j) := by
  have h := (rationalDefiningDifferentialMatrix_eq
    (compactUnitaryDefiningRepresentation p q) D).symm
  have hc := compactUnitaryDefiningRepresentation_coefficients p q
  exact congrArg (fun M ↦ M i j)
    (h.trans (congrArg (fun M ↦ M.map (tangentFunctional S D)) hc))

theorem quaternionicSiegelCompactHopfEquiv_upper (i j : Fin (p + q)) :
    quaternionicSiegelCompactHopfEquiv p q
        ((quaternionicSiegelLeviUniversalFinGL p q).val i j) =
      (compactUnitaryFactorUniversal p q).val i j := by
  have h := congrArg (fun M ↦ M i j) (quaternionicSiegelCompactForward_upper p q)
  exact (congrArg (quaternionicSiegelCompactHopfEquiv p q) h).symm.trans
    ((quaternionicSiegelCompactHopfEquiv p q).apply_symm_apply _)

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β hα hβ i₀
local notation "R" => quaternionicSiegelMatrixCoordinates p q
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q

/-- The inverse Levi comparison is the upper matrix block, in the standard unitary indexing. -/
theorem quaternionicSiegelLeviLieEquiv_inverse_matrix
    (z : (quaternionicSiegelProperParabolic p q α β hα hβ i₀).l) :
    (R) ((J).symm z) = (((E) z.val).val.toBlocks₁₁).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  have hf : complexificationLieHom (quaternionicSiegelRealLie ε hε).incl
      ((J).symm z) = z.val := congrArg Subtype.val ((J).apply_symm_apply z)
  have hm := quaternionicSiegelComplexification_matrix ε hε ((J).symm z)
  have he := (congrArg (E) hf).symm.trans hm
  ext i j
  exact (congrArg (fun A : LieAlgebra.Symplectic.sp Idx ℂ ↦
    A.val (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j))) he).symm

/-- The compact group and Lie algebra comparisons have the same differential. -/
theorem quaternionicSiegelPairComparison_inclusion (D : AlgebraicGroupLieAlgebra ℂ S) :
    (J) ((originalQuaternionicSiegelPair p q).inclusion D) =
      (L).inclusion (coordinateTangentMap (φ).toBialgHom D) := by
  have hm : (R) ((J).symm ((L).inclusion (coordinateTangentMap (φ).toBialgHom D))) =
      (compactUnitaryMatrixPair p q).inclusion D := by
    ext i j
    have hi := congrArg (fun M ↦ M i j)
      (quaternionicSiegelLeviLieEquiv_inverse_matrix p q α β hα hβ i₀
        ((L).inclusion (coordinateTangentMap (φ).toBialgHom D)))
    have ht := congrArg (fun A : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
      A (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j)))
      (quaternionicSiegelCompactTangent_matrix p q (coordinateTangentMap (φ).toBialgHom D))
    exact hi.trans (ht.trans ((LinearMap.congr_fun
      (coordinateTangentMap_functional (φ).toBialgHom D)
      ((U) (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j)))).trans
      ((congrArg (tangentFunctional S D) (quaternionicSiegelCompactHopfEquiv_upper p q i j)).trans
        (compactUnitaryMatrixPair_inclusion_entry p q D i j).symm)))
  have h := (R).injective (hm.trans ((R).apply_symm_apply
    ((compactUnitaryMatrixPair p q).inclusion D)).symm)
  exact (congrArg (J) h).symm.trans ((J).apply_symm_apply _)

end ClassicalFPP.SectionFive
