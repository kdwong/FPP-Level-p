import ClassicalFPP.ExternalOrdinaryInduction

/-! Actual normalized induction functors in the ordinary/cohomological
comparison. The geometric hypotheses of SR--V are not replaced by
arbitrary functors. The assertion below records the precise conclusion;
no external assertion for arbitrary geometric data is introduced.
-/

noncomputable section
open CategoryTheory LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A₀ B C E g₀ m h a : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [CommRing E] [HopfAlgebra ℂ E]
  [LieRing m] [LieAlgebra ℂ m] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup a] [Module ℂ a]
  {P : CartanPair A₀ g₀}

/-- The three actual relative parabolics and the two split-character
families occurring in the comparison. The split space is shared, so the
same continuous differential occurs on both ordinary inductions. -/
structure ComparisonData (Q : ProperThetaStableParabolic P B)
    (M : AlgebraicPair C m) (H : AlgebraicPair E h) (a : Type u)
    [AddCommGroup a] [Module ℂ a] where
  inner : NormalizedData Q.leviPair H
  innerSplit : SplitData inner a
  cartan : RelativeNormalizedInductionData M H
  outer : NormalizedData P.algebraicPair M
  outerSplit : SplitData outer a
  leviBracket : EnvelopingCoaction.PreservesBracket M.adjoint

namespace ComparisonData

variable {Q : ProperThetaStableParabolic P B} {M : AlgebraicPair C m}
  {H : AlgebraicPair E h} (D : ComparisonData Q M H a)

/-- The genuine normalized inner fine principal series. -/
def innerPrincipal (γ : PairModule.{u} H) (ν : Module.Dual ℂ a) : PairModule.{u} Q.leviPair :=
  (D.inner.parameterFunctor (D.innerSplit.character ν) Q.levi_preservesBracket).obj γ

/-- Compact-Cartan cohomological induction of the actual character twist. -/
def discreteCoefficient (τ : PairCharacter H) (γ : PairModule.{u} H) : PairModule.{u} M :=
  (D.cartan.rightInductionFunctor D.leviBracket D.cartan.degree).obj (pairCharacterTwist τ γ)

/-- Ordinary induction of a specified actual Levi coefficient, with the
unchanged split differential. The full Levi may include its split center. -/
def ordinaryFrom (Z : PairModule.{u} M) (ν : Module.Dual ℂ a) : PairModule.{u} P.algebraicPair :=
  (D.outer.parameterFunctor (D.outerSplit.character ν) P.preservesBracket).obj Z

/-- An actual surjective morphism from the specified induced module to
the prescribed irreducible representation. -/
def IsPrescribedQuotient (X Z : PairModule.{u} P.algebraicPair) : Prop :=
  X.IsIrreducible ∧ ∃ f : Z ⟶ X, Function.Surjective (PairModule.linearMap f)

/-- The same actual X remains a quotient after identifying the actual
Levi coefficient. This requires a representation isomorphism, not just
agreement of compact weights or infinitesimal characters. -/
theorem prescribed_quotient_of_coefficient_iso
    (τ : PairCharacter H) (γ : PairModule.{u} H) (ν : Module.Dual ℂ a)
    (X : PairModule.{u} P.algebraicPair)
    (hq : IsPrescribedQuotient X (D.ordinaryFrom (D.discreteCoefficient τ γ) ν))
    {Z : PairModule.{u} M} (e : D.discreteCoefficient τ γ ≅ Z) :
    IsPrescribedQuotient X (D.ordinaryFrom Z ν) := by
  obtain ⟨hirr, f, hf⟩ := hq
  let eI := (D.outer.parameterFunctor (D.outerSplit.character ν) P.preservesBracket).mapIso e
  refine ⟨hirr, eI.inv ≫ f, ?_⟩
  have he : Function.Surjective (PairModule.linearMap eI.inv) := by
    intro v
    refine ⟨PairModule.linearMap eI.hom v, ?_⟩
    exact LinearMap.congr_fun (congrArg PairModule.linearMap eI.hom_inv_id) v
  exact hf.comp he

end ComparisonData
end ClassicalFPP.OrdinaryInduction
