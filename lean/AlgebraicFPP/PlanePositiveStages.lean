import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGroupedImage

/-! The positive relative induction after combining equal planes.
The image theorem is used only at the strictly positive step. -/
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



/-- The ordinary induction in stages, its restriction formula, and
the realizations of the two inducing coefficients. The map on the
target may include the selected opposite summand. -/
structure Grouped (f : M t d ⟶ M t u) where
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℂ B]
  n : Type
  [lie : LieRing n]
  [alg : LieAlgebra ℂ n]
  Q : GKCoordinates B n
  [presentation : Q.Presentation]
  Z : Representations.{0} Q
  comparison : ParityTensor.Grouping U Z
  F : NormalizedData P.pairCoordinates Q
  χ : PairCharacter F.parabolicData.parabolicPair
  trivial : (χ.value : B) = 1
  e : L.induction.obj U ≅ (F.parameterFunctor χ P.preservesBracket).obj Z
  W : Representations.{0} P.pairCoordinates
  b : (F.parameterFunctor χ P.preservesBracket).obj Z ⟶ W
  inc : W ⟶ M t u
  injective : Function.Injective (linearMap inc)
  formula : L.incl i ≫ f = e.hom ≫ b ≫ inc

attribute [instance] Grouped.ring Grouped.hopf Grouped.lie Grouped.alg Grouped.presentation

/-- The two full linear blocks are considered before the determinant
condition. The last implication is the positive image theorem for
this particular grouped datum. -/
def ByGrouping (D : CompactWeightData P) (y : Fin r → ℝ) (f : M t d ⟶ M t u) :=
  ∃ G : L.Grouped i f,
    ParityTensor.Full G.comparison.small.T G.comparison.small.d ∧
    ParityTensor.Full G.comparison.large.T G.comparison.large.d ∧
    (StrictAfterGrouping y d → G.Z.IsIrreducible → PositiveImage.Retains D G.b)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem positive_of_grouping {y : Fin r → ℝ} {f : M t d ⟶ M t u}
    (hy : ∀ k, 0 ≤ y k) (hd : Dominant y d) (hu : U.IsIrreducible)
    (hg : L.ByGrouping i D y f) : L.PositiveRestriction i D f := by
  obtain ⟨G,hs,hl,hp⟩ := hg
  exact L.restrict_grouped i hy hd hu G.comparison hs hl G.F G.χ G.e G.b G.inc
    G.injective f G.formula hp

#print axioms positive_of_grouping
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
