import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminant
import ClassicalFPP.SectionFiveQuaternionicSiegelModuleComparison
import ClassicalFPP.PairCategory
import ClassicalFPP.RationalConnectedIntertwiners

/-! The full nilradical determinant as the native unitary determinant power. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
variable (p q : ℕ)
private local instance siegelDeterminantComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "U" => originalQuaternionicSiegelPair p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : LieRing (quaternionicSiegelComplexLie p q) := inferInstance
private local instance : LieAlgebra ℂ (quaternionicSiegelComplexLie p q) := inferInstance

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β hα hβ i₀
local notation "χ" => (Q).determinantPairCharacter
local notation "η" => quaternionicSiegelDeterminantCharacter p q (p + q + 1)

/-- The differential of the actual nilradical determinant is the differential of the native determinant power. -/
theorem quaternionicSiegel_determinant_differential (x : quaternionicSiegelComplexLie p q) :
    (χ).differential ((J) x) = (η).differential x := by
  let A := quaternionicSiegelComplexification ε hε x
  have hx : (E) ((J) x).val = symplecticLevi A :=
    (congrArg (E) (quaternionicSiegelLeviLieEquiv_inclusion p q α β hα hβ i₀ x)).trans
      (quaternionicSiegelComplexification_matrix ε hε x)
  have htr : (quaternionicSiegelMatrixCoordinates p q x).trace = A.trace := by
    change (∑ k : Fin (p + q), A (finSumFinEquiv.symm k) (finSumFinEquiv.symm k)) =
      ∑ i : Fin p ⊕ Fin q, A i i
    exact finSumFinEquiv.symm.sum_comp (fun i : Fin p ⊕ Fin q ↦ A i i)
  calc
    _ = ((p + q + 1 : ℕ) : ℂ) * A.trace :=
      quaternionic_radicalTrace_of_matrix_equiv p q (Q)
        (quaternionicSiegelRadicalEquiv p q α β hα hβ i₀)
        (quaternionicSiegelRadicalEquiv_val p q α β hα hβ i₀) ((J) x) A hx
    _ = ((p + q + 1 : ℕ) : ℂ) * (quaternionicSiegelMatrixCoordinates p q x).trace :=
      congrArg (fun z : ℂ ↦ ((p + q + 1 : ℕ) : ℂ) * z) htr.symm
    _ = _ := (quaternionicSiegelDeterminantCharacter_differential p q (p + q + 1) x).symm

/-- On the identical vector space, transport of the full nilradical twist
is the native unitary determinant twist to the power `p+q+1`, as a full joint module. -/
def quaternionicSiegel_determinant_twist_iso (Z : GKModule.{0} (Q).leviPair) :
    quaternionicSiegelUnitaryModule p q α β hα hβ i₀ (pairCharacterTwist (χ) Z) ≅
      pairCharacterTwist (η) (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z) := by
  letI := quaternionicSiegelUnitaryTangent_finite p q
  have hintertwines (X₁ X₂ : GKModule.{0} U) (f : X₁.V →ₗ[ℂ] X₂.V)
      (hf : ∀ x v, f (X₁.action x v) = X₂.action x (f v)) : X₁.Intertwines X₂ f := by
    letI := X₁.coaction
    letI := X₂.coaction
    refine ⟨hf, ?_⟩
    change X₂.coact.comp f = (f.rTensor S).comp X₁.coact
    symm
    apply colinear_of_lieIntertwining_of_connected (compactUnitaryFactor_pointsSeparate p q)
      (compactLeviComplexCoordinate_connected (p + q) (compactFactorSignedLevel p q 1)) f
    intro D v
    calc
      _ = f (X₁.action ((U).inclusion D) v) :=
        congrArg f (LinearMap.congr_fun (X₁.differential D) v).symm
      _ = X₂.action ((U).inclusion D) (f v) := hf _ v
      _ = _ := LinearMap.congr_fun (X₂.differential D) (f v)
  let M := quaternionicSiegelUnitaryModule p q α β hα hβ i₀ (pairCharacterTwist (χ) Z)
  let N := pairCharacterTwist (η) (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z)
  have ha (x : quaternionicSiegelComplexLie p q) (v : Z.V) :
      (show Z.V from M.action x v) = (show Z.V from N.action x v) := by
    calc
      _ = Z.action ((J) x) v + (χ).differential ((J) x) • v :=
        pairCharacterTwist_action (χ) Z ((J) x) v
      _ = Z.action ((J) x) v + (η).differential x • v :=
        congrArg (fun z : ℂ ↦ Z.action ((J) x) v + z • v)
          (quaternionicSiegel_determinant_differential p q α β hα hβ i₀ x)
      _ = _ := (pairCharacterTwist_action (η)
        (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z) x v).symm
  let e : M.V ≃ₗ[ℂ] N.V := LinearEquiv.refl ℂ Z.V
  apply GKModule.isoOfLinearEquiv e
  apply hintertwines M N e.toLinearMap
  intro x v
  exact ha x v

end ClassicalFPP.SectionFive
