import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLongStages

/-! The long operator on the separate tempered constituents. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}

open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)


variable {B n : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing n] [LieAlgebra ℂ n]
    {Q : GKCoordinates B n} [pQ : Q.Presentation]
    (O : NormalizedData P.pairCoordinates Q)
    (I : NormalizedData Q N.M)
    (χ : PairCharacter O.parabolicData.parabolicPair)

open ClassicalFPP.SectionSeven.Orientation
local notation "inner" => I.parameterFunctor (zeroTwist I) pQ.preservesBracket
local notation "outer" => O.parameterFunctor χ P.preservesBracket
local notation "c₀" => (inner).obj N.Z
local notation "c₁" => (inner).obj U
local notation "evals" => O.StagedEvaluation I P.preservesBracket pQ.preservesBracket
  χ (zeroTwist I)

/-- The normalized standard integral in stages. The comparison on the target
includes the zero block. The positive image theorem is only used when the
relative coefficient is irreducible and the grouped parameter is strict. -/
structure OppositeIntegral
    (D : CompactWeightData P) (y : Fin r → ℝ)
    (he : ∀ X, (evals) X L.data L.χ) (f : M t d ⟶ M t u) where
  W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates
  b : (outer).obj (c₀) ⟶ W.obj (c₀)
  w : W.obj (c₀) ≅ M t u
  formula : f = L.e.hom ≫ (Classical.choose (he N.Z)).hom ≫ b ≫ w.hom
  summand : ∀ (X : Representations.{0} N.M) (m : X ⟶ N.Z) (s : N.Z ⟶ X),
    X.IsIrreducible → m ≫ s = 𝟙 X →
    ∃ b' : (outer).obj ((inner).obj X) ⟶ W.obj ((inner).obj X),
      (outer).map ((inner).map m) ≫ b = b' ≫ W.map ((inner).map m) ∧
      (StrictAfterGrouping y d → ((inner).obj X).IsIrreducible →
        SectionThree.PositiveLanglandsImage D b')

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem positive_restriction {y : Fin r → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : Dominant y d)
    (hu : U.IsIrreducible) (hip : i ≫ p = 𝟙 U)
    {he : ∀ X, (evals) X L.data L.χ} {f : M t d ⟶ M t u}
    (integral : L.OppositeIntegral O I χ D y he f)
    (hsimple : (c₁).IsIrreducible) :
    L.PositiveRestriction i D f := by
  obtain ⟨b',hi,hb⟩ := integral.summand U i p hu hip
  obtain ⟨e,inc,inj,h⟩ := L.restrict_in_stages i p O I χ hip he integral.W
    integral.b b' hi integral.w f integral.formula
  exact ⟨_,_,e,b',inc,PositiveImage.of_standard b' (hb (dominant_strict hd hy) hsimple),inj,h⟩

#print axioms positive_restriction
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
