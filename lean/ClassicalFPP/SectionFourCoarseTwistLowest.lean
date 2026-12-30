import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourContentLeviDefining
import ClassicalFPP.SectionFourCentralWeights
import ClassicalFPP.SectionFourGradedDeterminantWeight
import ClassicalFPP.SectionFourParabolicTwistLowest

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The grading is fixed by every point of its original compact Levi. -/
theorem originalGradedLeviGrading_fixed (c : Fin n → ℝ)
    (p : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) →ₐ[ℂ] ℂ) :
    atPoint p (originalGradedLeviPair n c).adjoint (originalContentLeviGrading n c) =
      originalContentLeviGrading n c := by
  have hfull : atPoint p (originalCompactLeviAmbientPair n c).adjoint
      (originalNativeParameterElement n c) = originalNativeParameterElement n c :=
    (congrArg (LinearMap.tensorComponent p.toLinearMap)
      (originalCompactLeviAdjoint_fixes_grading n c)).trans (by simp)
  apply Subtype.ext
  exact (atPoint_natural p (originalGradedLevi n c).incl.toLinearMap
    (originalGradedLeviPair_adjoint n c) (originalContentLeviGrading n c)).symm.trans hfull

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "D" => originalNativeCompactWeightData n
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s
local notation "H" => originalNativeCompactCartanParameter n s
local notation "χ" => originalContentLeviDeterminantCharacter n s 1
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (coarseContentParabolic n μ hμ hc))
include C
local notation "κ" => parabolicCharacterWeight C (χ)

/-- Every occurring compact highest weight of the actual irreducible
coarse Levi representation has the same value on its grading. -/
theorem coarseContentLevi_highestWeights_grading_eq
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η) :
    ξ H = η H := by
  obtain ⟨u, hu, huT, _⟩ := hξ
  obtain ⟨v, hv, hvT, _⟩ := hη
  have ht : (Q).leviPair.inclusion (C.tangent H) = originalContentLeviGrading n s :=
    Subtype.ext (C.tangent_eq H)
  apply occurring_central_tangent_weights_eq Z hZ
    (compactLeviComplexAlgebraicPointsSeparate n s) (C.tangent H) _ _
    τ σ hτ hσ (ξ H) (η H) u v hu hv (huT H) (hvT H)
  · intro Y
    apply Subtype.ext
    exact (congrArg (fun z : (Q).l ↦ ((⁅z, Y⁆ : (Q).l) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)) ht).trans
        ((originalNativeParameterElement_centralizer n s Y.val).mpr Y.property)
  · intro p
    exact (congrArg (atPoint p (Q).leviPair.adjoint) ht).trans
      ((originalGradedLeviGrading_fixed n s p).trans ht.symm)

/-- The determinant cross term is constant on all occurring compact
highest weights of the actual irreducible coarse Levi representation. -/
theorem coarseContentTwist_cross
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η) :
    (D).weightForm κ ξ = (D).weightForm κ η := by
  have he := coarseContentLevi_highestWeights_grading_eq n μ hμ hc C Z hZ
    τ σ ξ η hτ hσ hξ hη
  have hf (ζ : C.Weight) : (D).weightForm κ ζ =
      ((n + 1 : ℕ) : ℝ) * (ζ H).re :=
    originalGradedDeterminantWeight_coarse_form n s
      (signContentGrading_values _) C.tangent C.tangent_eq ζ
  exact (hf ξ).trans ((congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℝ) * z.re) he).trans (hf η).symm)

/-- The actual integral determinant twist identifies all lowest compact
types of the coarse Levi in both directions, including every tied minimum. -/
theorem coarseContentTwist_lowest_iff
    (Z : Representations.{0} (Q).leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviLowest (pairCharacterTwist (χ) Z)
      (characterTwistLeviType (χ).value τ) (ξ + κ) ↔ C.IsLeviLowest Z τ ξ :=
  parabolicCharacter_lowest_iff C (χ) Z
    (coarseContentParabolic_compact_positive n μ hμ hc)
    (coarseContentTwist_cross n μ hμ hc C Z hZ) τ ξ

end ClassicalFPP.SectionFour
