import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFourTrivialRelativeCompactSpan
import ClassicalFPP.SectionFourTrivialWallPointSeparation
import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.SectionFourCompactMatrixCovariance

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv Representation
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section Reciprocity

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

private def RelativeEvaluationBijective
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V) : Prop :=
  Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c)

private theorem relativeEvaluationBijective_of_tangent_intersection
    (Q : GKCoordinates A P.inclusion.range) [Q.Presentation] (V : Representations.{0} Q)
    (hinc : P.inclusion.range.incl.comp Q.inclusion = P.inclusion)
    (hco : (P.inclusion.range.incl.toLinearMap.rTensor A).comp Q.adjoint.coact =
      P.adjoint.coact.comp P.inclusion.range.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (X : g),
      coactComponent (tangentFunctional A D) X = ⁅P.inclusion D, X⁆)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ X : N.parabolicData.parabolic,
      X.val ∈ P.inclusion.range → X ∈ N.parabolicData.parabolicPair.inclusion.range) :
    RelativeEvaluationBijective N hP χ Z V.coaction :=
  ⟨N.parameterEvaluationCompactHom_injective hP χ Z hspan V.coaction,
    N.parameterEvaluationCompactHom_surjective_of_tangent_intersection hP χ Z
      P.inclusion.range Q V hinc hco hder hspan hinter⟩

end Reciprocity

variable {n : ℕ} (x y : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "A" a:arg => lemma47SplitAmbientPair a

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

private theorem splitLevi_tangent_conjugation
    (z : WithConv ((B y) →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ (B y)) :
    atPoint z.ofConv (L y).adjoint ((L y).inclusion D) =
      (L y).inclusion (conjugateTangent z D) := by
  apply Subtype.ext
  have he := (atPoint_natural z.ofConv (l y).incl.toLinearMap
    (lemma47SplitLeviPair_adjoint y) ((L y).inclusion D)).symm
  exact he.trans ((A y).inclusion_conjugateTangent
    (lemma47SplitAmbient_preservesBracket y)
    (lemma47SplitAmbient_differential y)
    (LieAlgebra.center_eq_bot ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)) z D)

local notation "k" => (L y).inclusion.range

private def splitLeviCompactSubcomodule (hBy : AlgebraicPointsSeparate (B y)) :
    let _ := (L y).adjoint
    TauCeti.Subcomodule ℂ (B y) (l y) :=
  subcomoduleOfAlgebraicPoints hBy (L y).adjoint (k).toSubmodule (by
    intro a X hX
    obtain ⟨D, rfl⟩ := hX
    exact ⟨conjugateTangent (toConv a) D, (splitLevi_tangent_conjugation y (toConv a) D).symm⟩)

private def splitLeviCompactPair (hBy : AlgebraicPointsSeparate (B y)) :
    GKCoordinates (B y) (k) where
  inclusion := (L y).inclusion.rangeRestrict
  adjoint :=
    let _ := (L y).adjoint
    (splitLeviCompactSubcomodule y hBy).instComodule

private theorem splitLeviCompact_inclusion_bijective (hBy : AlgebraicPointsSeparate (B y)) :
    Function.Bijective (splitLeviCompactPair y hBy).inclusion := by
  refine ⟨?_, (L y).inclusion.surjective_rangeRestrict⟩
  intro D E he
  have h := congrArg (fun X : k ↦ (X.val : l y).val) he
  apply coordinateTangentMap_injective_of_surjective (r y)
    (lemma47SplitCompactComplexRestriction_surjective y)
  apply (originalSymplecticCartanPair n).injective_inclusion
  exact h

private theorem splitLeviCompact_inclusion_conjugateTangent (hBy : AlgebraicPointsSeparate (B y))
    (a : WithConv ((B y) →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ (B y)) :
    let Q := splitLeviCompactPair y hBy
    atPoint a.ofConv Q.adjoint (Q.inclusion D) = Q.inclusion (conjugateTangent a D) := by
  intro Q
  apply Subtype.ext
  letI := (L y).adjoint
  letI := Q.adjoint
  have he := (atPoint_natural a.ofConv (k).incl.toLinearMap
    (TauCeti.Subcomodule.subtype (splitLeviCompactSubcomodule y hBy)).map_coact
    (Q.inclusion D)).symm
  change (k).incl (atPoint a.ofConv Q.adjoint (Q.inclusion D)) =
    (L y).inclusion (conjugateTangent a D)
  exact he.trans (splitLevi_tangent_conjugation y a D)

private theorem splitLeviCompact_adjoint_map (hBy : AlgebraicPointsSeparate (B y)) :
    let Q := splitLeviCompactPair y hBy
    ((k).incl.toLinearMap.rTensor (B y)).comp Q.adjoint.coact =
      (L y).adjoint.coact.comp (k).incl.toLinearMap := by
  intro Q
  letI := (L y).adjoint
  letI := Q.adjoint
  exact (TauCeti.Subcomodule.subtype (splitLeviCompactSubcomodule y hBy)).map_coact

variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction x)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hxy : ∀ a b : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y b →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x b)

local notation "N" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

local notation "hL" => lemma47SplitWallLevi_preservesBracket y

set_option maxHeartbeats 550000 in
/-- Algebraic Frobenius reciprocity for the actual relative standard
module. Its isomorphism is given by the original inducing evaluation. -/
theorem lemma47SplitWall_parameterEvaluation_bijective
    (χ : PairCharacter (lemma47SplitWallNormalizedData x y φ hφ hBx hxy).parabolicData.parabolicPair)
    (Z : Representations.{0} (lemma47SplitLeviPair x))
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ (B y) V) :
    RelativeEvaluationBijective («P» := lemma47SplitLeviPair y) («L» := lemma47SplitLeviPair x)
      (lemma47SplitWallNormalizedData x y φ hφ hBx hxy) (lemma47SplitWallLevi_preservesBracket y) χ Z c := by
  let hBy := lemma47WallCompactAlgebraicPointsSeparate y
  let Q := splitLeviCompactPair y hBy
  letI : Q.Presentation := GKCoordinates.Presentation.subalgebra
    (P := lemma47SplitLeviPair y) (U := (lemma47SplitLeviPair y).inclusion.range)
    inferInstance Q (LieHom.ext fun _ ↦ rfl) (splitLeviCompact_adjoint_map y hBy)
  let V₀ := Q.fullTangentRationalModule (splitLeviCompact_inclusion_bijective y hBy) hBy
    (splitLeviCompact_inclusion_conjugateTangent y hBy) c
  have he : V₀.coaction = c :=
    Q.fullTangentRationalModule_coaction (splitLeviCompact_inclusion_bijective y hBy)
      hBy (splitLeviCompact_inclusion_conjugateTangent y hBy) c
  rw [← he]
  refine relativeEvaluationBijective_of_tangent_intersection
    («P» := lemma47SplitLeviPair y) («L» := lemma47SplitLeviPair x)
    (N) hL χ Z Q V₀ rfl (splitLeviCompact_adjoint_map y hBy)
    (splitAdjoint_differential_of_inclusion y (L y)
      (l y).incl Subtype.val_injective (lemma47SplitLeviPair_inclusion y) (lemma47SplitLeviPair_adjoint y))
    (lemma47Split_relative_compact_span x y) ?_
  intro X hX
  obtain ⟨D, hD⟩ := hX
  have hc : X.val.val ∈ (originalSymplecticCartanPair n).pairCoordinates.inclusion.range :=
    ⟨coordinateTangentMap (r y) D, congrArg Subtype.val hD⟩
  have hp : X.val.val ∈ (A x).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    exact ⟨hc, X.property⟩
  obtain ⟨E, hE⟩ := hp
  refine ⟨E, Subtype.ext (Subtype.ext ?_)⟩
  change ((coordinateRestrictedPair (L y) φ).inclusion E).val = X.val.val
  exact (splitWallLevi_tangent x y φ hφ E).trans hE

end ClassicalFPP.SectionFour
