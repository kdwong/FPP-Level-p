import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.OrdinaryCompactMultiplicityFinite
import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import ClassicalFPP.RationalComoduleHomModule
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation


/-! Finite multiplicities for the two relative inductions in Proposition 4.5. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

/-- Frobenius evaluation embeds each compact multiplicity space into the
multiplicity space for the restriction of the same finite-dimensional module. -/
theorem compactAdmissible_induction
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : PairCoordinates A g} {L : PairCoordinates B l}
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (Z : GKModule.{0} L) (hZ : Z.CompactAdmissible)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    ((N.parameterFunctor χ hP).obj Z).CompactAdmissible := by
  intro V _ _ _ c
  let _ := c
  let S := (N.parameterFunctor χ hP).obj Z
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let _ := S.coaction
  let c' : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let _ := c'
  let _ := W.coaction
  have hw : W.coaction = Z.coaction :=
    N.parameterFibre_coaction_eq χ Z hχ
  have hf : Module.Finite ℂ (Hom ℂ B V W.V) := by
    change Module.Finite ℂ (homModule (A := B) (V := V) (W := Z.V) c' W.coaction)
    rw [hw]
    exact hZ V c'
  let _ : IsNoetherian ℂ (Hom ℂ B V W.V) := comoduleHom_isNoetherian_of_finite
  exact Module.Finite.of_injective (N.parameterEvaluationCompactHom hP χ Z c)
    (N.parameterEvaluationCompactHom_injective hP χ Z hspan c)

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "C" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)

/-- The finite sign coefficient is one-dimensional. -/
theorem zeroPrincipalStage_compactAdmissible (c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
    (S : Finset (Fin n))
    (h : ∀ i j, w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j) :
    (zeroPrincipalStageCoefficient c f hf (centralSubsetSignModule S)).CompactAdmissible := by
  let N := zeroPrincipalStageNormalizedData c f hf
  let χ := zeroPrincipalStageZeroCharacter c f hf
  let hP := zeroPrincipalStage_levi_preservesBracket c
  let Z : GKModule.{0} (zeroSignCartanPair n) := centralSubsetSignModule S
  haveI : Module.Finite ℂ Z.V := inferInstanceAs (Module.Finite ℂ ℂ)
  intro V _ _ _ ρ
  exact N.parameterEvaluation_compactHom_finite hP χ Z ρ
    (N.parameterEvaluationCompactHom_injective hP χ Z
      (zeroPrincipalStage_tangent_span c (zeroPrincipalStage_parabolic_le c h)) ρ)

/-- The assertion includes arbitrary discrete-plane coefficients of finite
compact multiplicity. It applies at every continuous parameter. -/
theorem mixedSplitStage_compactAdmissible (d c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] C d)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (C d)) (φ : ℝ → ℂ)
    (Z : GKModule.{0} (lemma47SplitLeviPair d)) (hZ : Z.CompactAdmissible) :
    let M := splitStageNormalizedData d c f hf hB
    let ξ := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d φ)
    ((M.parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj Z).CompactAdmissible := by
  intro M ξ
  exact M.compactAdmissible_induction (splitStage_levi_preservesBracket c) ξ rfl Z hZ
    (lemma47Split_relative_compact_span d c)

end ClassicalFPP.SectionFour
