import SharedGK.BernsteinEvaluation
import SharedGK.BernsteinCoordinates
import SharedGK.CanonicalLie
import SharedGK.Induction

/-! Normalized left cohomological induction in every degree. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)


abbrev ambientBlocks (P : CartanPair A₀ g₀) : FiniteCoalgebraDecomposition (ℂ ⊗[ℝ] A₀) :=
  GK.blocks (ambient P ha)

abbrev leviBlocks : FiniteCoalgebraDecomposition B := GK.blocks (restricted Q hb)

local notation "D" => ambientBlocks ha P
local notation "S" => leviBlocks Q hb
local notation "r" => compactMap Q ha hb
local notation "E" => ambientIdentity ha P
local notation "F" => restrictedIdentity Q hb
local instance ambientIndices : DecidableEq (D).Index := (D).decidable
local instance leviIndices : DecidableEq (S).Index := (S).decidable
include hb in
private theorem projectives : EnoughProjectives (GKModule.{0} Q.ambientPair) :=
  PairHecke.enoughProjectives (S).summand (S).internal (S).finite Q.ambient_preservesBracket

/-- The comparison of the Bernstein functors derives in all degrees. -/
private abbrev bernstein (n : ℕ) : GKModule.{0} Q.ambientPair ⥤ GKModule.{0} P.pairCoordinates :=
  letI := projectives Q hb
  PairHecke.bernsteinDerived (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite Q.compactPairRestriction P.preservesBracket
      Q.ambient_preservesBracket n

private abbrev compactFunctor : GKModule.{0} Q.ambientPair ⥤ GKModule.{0} P.pairCoordinates :=
  PairHecke.bernsteinFunctor (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite Q.compactPairRestriction P.preservesBracket
    Q.ambient_preservesBracket

/-- The same balanced tensor product on the specified groups of points. -/
def bernsteinComparison :
    compactFunctor Q ha hb ⋙ (E).functor ≅ (F).functor ⋙ (r).bernstein := by
  let u := @PairHecke.bernsteinIdentity (ℂ ⊗[ℝ] A₀) B (D).Index (S).Index
    (ℂ ⊗[ℝ] g₀) _ _ _ _ _ _ _ _ (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite _ _ _ _ (ambient_same ha P) (restricted_same Q hb)
    Q.compactPairRestriction (r).restriction rfl rfl P.preservesBracket
    Q.ambient_preservesBracket (standardPresentation (ambient P ha)).preservesBracket
    (standardPresentation (restricted Q hb)).preservesBracket
  let a := GKModule.evaluation (P := standard (ambient P ha)) (standardPresentation (ambient P ha))
  let b := PairCoordinates.Same.idFunctor (restricted_same Q hb)
  let a₀ := PairCoordinates.Same.idFunctor (ambient_same ha P)
  let b₁ := GKModule.evaluation (P := standard (restricted Q hb)) (standardPresentation (restricted Q hb))
  let i : (E).functor ≅ a₀ ⋙ a :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ GK.hom_ext rfl)
  let j : b ⋙ b₁ ≅ (F).functor :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ GK.hom_ext rfl)
  exact Functor.isoWhiskerLeft (compactFunctor Q ha hb) i ≪≫
    (Functor.associator _ a₀ a).symm ≪≫ Functor.isoWhiskerRight u a ≪≫
    Functor.associator b _ a ≪≫ Functor.isoWhiskerLeft b (r).bernsteinEvaluation ≪≫
    (Functor.associator b b₁ (r).bernstein).symm ≪≫ Functor.isoWhiskerRight j _

def leftBernsteinIdentity (n : ℕ) :
    bernstein Q ha hb n ⋙ (E).functor ≅ (F).functor ⋙ (r).leftBernstein n := by
  letI := projectives Q hb
  letI : (E).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (F).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (E).functor.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : (F).functor.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact LeftDerived.projectionIso (compactFunctor Q ha hb) (E).functor (F).functor
    (bernsteinComparison Q ha hb) n

/-- The opposite-parabolic construction uses the positive determinant,
as in the normalized right induction functor. -/
def leftInductionIdentity (n : ℕ) :
    Q.leftCohomologicalInductionFunctor (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite n ⋙ (E).functor ≅
      (leviIdentity Q hb).functor ⋙ leftInduction Q ha hb n :=
  composeIdentity (normalizedInductionIdentity Q hb) (leftBernsteinIdentity Q ha hb n)

end ClassicalFPP.ABPTV
