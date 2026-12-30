import ClassicalFPP.SectionFourWallInduction

/-! Restriction to the moving Levi in Proposition 4.10 agrees with
the outer evaluation in normalized induction in stages. -/

open CategoryTheory
noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 2200
set_option maxHeartbeats 55000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem evaluated_transport_eq
    {A g V : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {P : GKCoordinates A g} [P.Presentation]
    {X Y : Representations.{0} P} (h : X = Y) (ε : Y.V →ₗ[ℂ] V) :
    (⟨X, transportAmbientEvaluation h ε⟩ : Σ W : Representations.{0} P, W.V →ₗ[ℂ] V) = ⟨Y, ε⟩ := by
  subst X
  rfl

section Split
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (d c : Fin n → ℝ)
local notation:max "B" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
variable (h : ∀ u v, w c u < w c v → w d u < w d v)
    (f : B c →ₐc[ℂ] B d) (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (B d))
local notation "P" => originalSymplecticCartanPair n
local notation "O" => lemma47SplitNormalizedData c
local notation "F" => lemma47SplitNormalizedData d
local notation "M" => lemma47SplitWallNormalizedData d c f hf hB h
local notation "χ₀" => zeroPrincipalStageParameter c (fun _ ↦ 0)
local notation "hL" => lemma47SplitWallLevi_preservesBracket c

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 2400
set_option maxHeartbeats 400000
set_option Elab.async false
include h

local notation:max "ξ₀" ν:arg => (ν).pullbackAlong (lemma47SplitWallParabolicInclusion d c)
  (lemma47SplitWallParabolicInclusion_tangent d c f hf hB)
  (lemma47SplitWallParabolicInclusion_adjoint d c f hf hB)

private theorem splitWall_evaluated_restriction (χ : PairCharacter (lemma47SplitParabolicPair d))
    (hχ : (χ.value : B d) = 1) (Z : Representations.{0} (lemma47SplitLeviPair d))
    (A₀ : Σ X : Representations.{0} (P).pairCoordinates, X.V →ₗ[ℂ] Z.V)
    (hA : A₀ = evaluatedNormalizedInduction F (P).preservesBracket χ Z)
    (D : Σ U : Representations.{0} (lemma47SplitLeviPair c), U.V →ₗ[ℂ] Z.V)
    (hD : D = evaluatedNormalizedInduction M hL (ξ₀ χ) Z)
    (R : Representation.IntertwiningMap
      ((pointRepresentation A₀.1.coaction).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c)))
      (pointRepresentation D.1.coaction))
    (hR : ∀ x, D.2 (R x) = A₀.2 x) :
    IsStageRestriction O (P).preservesBracket χ₀ (X := A₀.1) (U := D.1) R.toLinearMap := by
  have hξ : ξ₀ χ = (show PairCharacter (M).parabolicData.parabolicPair from
      splitStageInnerParameter d c f hf hB χ) := by
    rfl
  have hD' : D = evaluatedNormalizedInduction M hL (splitStageInnerParameter d c f hf hB χ) Z :=
    hD.trans (congrArg (fun t ↦ evaluatedNormalizedInduction M hL t Z) hξ)
  clear hD
  subst A₀
  subst D
  exact splitWall_isStageRestriction d c h f hf hB χ hχ Z
    (X := ((F).parameterFunctor χ (P).preservesBracket).obj Z) rfl R hR

private theorem splitWall_on_modules (χ : PairCharacter (lemma47SplitParabolicPair d))
    (hχ : (χ.value : B d) = 1) (Z : Representations.{0} (lemma47SplitLeviPair d))
    (X : Representations.{0} (P).pairCoordinates) (ε : X.V →ₗ[ℂ] Z.V)
    (hA : (⟨X, ε⟩ : Σ W : Representations.{0} (P).pairCoordinates, W.V →ₗ[ℂ] Z.V) =
      evaluatedNormalizedInduction F (P).preservesBracket χ Z)
    (U : Representations.{0} (lemma47SplitLeviPair c)) (η : U.V →ₗ[ℂ] Z.V)
    (hD : (⟨U, η⟩ : Σ W : Representations.{0} (lemma47SplitLeviPair c), W.V →ₗ[ℂ] Z.V) =
      evaluatedNormalizedInduction M hL (ξ₀ χ) Z)
    (R : Representation.IntertwiningMap
      ((pointRepresentation X.coaction).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c)))
      (pointRepresentation U.coaction))
    (hR : ∀ x, η (R x) = ε x) :
    IsStageRestriction O (P).preservesBracket χ₀ (X := X) (U := U) R.toLinearMap :=
  splitWall_evaluated_restriction d c h f hf hB χ hχ Z ⟨X, ε⟩ hA ⟨U, η⟩ hD R hR

end Split

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  prescribedIntermediateRestriction

section Intermediate

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation "slen" => (complementaryWallTimes x E).card

variable (bside : Bool)

local notation "idx" => prescribedIntermediateSide e d S bside
local notation "a" => prescribedComplementaryFlags e d S s idx
local notation "D" => prescribedFineCoefficient e d hd he S s href Z idx
local notation "part" => prescribedComplementaryFlags_associated e d S s href idx

local notation "φ" => prescribedIntermediateCompactRefinement e d S s href bside
local notation "sep" => lemma47WallCompactAlgebraicPointsSeparate a
local notation "lt" => prescribedIntermediateSide_refines e d S s href bside
local notation "N" => lemma47SplitWallNormalizedData a c (φ).val (φ).property sep lt
local notation "inc" => lemma47SplitWallParabolicInclusion a c
local notation "hL" => lemma47SplitWallLevi_preservesBracket c
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e a (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong inc
  (lemma47SplitWallParabolicInclusion_tangent a c (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint a c (φ).val (φ).property sep)
local notation:max "Std" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v idx

local notation:max "T" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z bside t v

local notation:max "ambientEq" t:arg v:arg =>
  prescribedIntermediateAmbientStandard_eq e d hd he S s href Z bside t v
local notation:max "nativeStd" t:arg v:arg =>
  (((lemma47SplitNormalizedData a).parameterFunctor (χ t v) (P).preservesBracket).obj (D).inducing)

local notation:max "nativeEval" t:arg v:arg =>
  (lemma47SplitNormalizedData a).parameterEvaluation (P).preservesBracket (χ t v) (D).inducing

private theorem intermediate_pair_eq (t : J → ℂ) (v : ℂ) :
    (⟨T t v, prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v⟩ :
      Σ U : Representations.{0} (L c), U.V →ₗ[ℂ] (D).inducing.V) =
      evaluatedNormalizedInduction N hL (ξ t v) (D).inducing := rfl

private theorem intermediate_full_eq (t : J → ℂ) (v : ℂ) :
    (⟨Std t v, prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v⟩ :
      Σ X : Representations.{0} (P).pairCoordinates, X.V →ₗ[ℂ] (D).inducing.V) =
      evaluatedNormalizedInduction (lemma47SplitNormalizedData a) (P).preservesBracket (χ t v) (D).inducing :=
  evaluated_transport_eq (ambientEq t v) (nativeEval t v)

/-- The outer inducing evaluation on either side of the initial change of flag. -/
theorem prescribedIntermediateRestriction_isStage (t : J → ℂ) (v : ℂ) :
    IsStageRestriction (lemma47SplitNormalizedData c) (P).preservesBracket
      (zeroPrincipalStageParameter c (fun _ ↦ 0))
      (X := Std t v) (U := T t v)
      (prescribedIntermediateRestriction e d hd he S s href Z bside t v).toLinearMap :=
  splitWall_on_modules a c lt (φ).val (φ).property sep (χ t v) rfl
    (D).inducing
    (Std t v) (prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v)
    (intermediate_full_eq e d hd he S s href Z bside t v)
    (T t v) (prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v)
    (intermediate_pair_eq e d hd he S s href Z bside t v)
    (prescribedIntermediateRestriction e d hd he S s href Z bside t v)
    (prescribedIntermediateRestriction_evaluation e d hd he S s href Z bside t v)

end Intermediate

end ClassicalFPP.SectionFour
