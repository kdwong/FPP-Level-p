import SharedGK.Modules.Basic
import ClassicalFPP.BernsteinDerived
import SharedGK.CompactFunctors.BernsteinCoordinates
import SharedGK.Comparison.CanonicalLie
import SharedGK.ParabolicPairs.Induction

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
local instance ambientIndices : DecidableEq (D).Index := (D).decidable
local instance leviIndices : DecidableEq (S).Index := (S).decidable
def bernsteinComparison :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    PairHecke.bernsteinFunctor (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite Q.compactPairRestriction P.preservesBracket
      Q.ambient_preservesBracket ≅ (r).bernstein := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  exact (r).bernsteinPresentation (P := P.pairCoordinates) (Q := Q.ambientPair)
    rfl rfl rfl rfl Q.compactPairRestriction rfl rfl

def deriveLeftIso {C D₀ : Type*} [Category* C] [Category* D₀]
    [Abelian C] [Abelian D₀] [EnoughProjectives C] {F G : C ⥤ D₀}
    [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) : F.leftDerived n ≅ G.leftDerived n where
  hom := e.hom.leftDerived n
  inv := e.inv.leftDerived n
  hom_inv_id := by rw [← NatTrans.leftDerived_comp, e.hom_inv_id, NatTrans.leftDerived_id]
  inv_hom_id := by rw [← NatTrans.leftDerived_comp, e.inv_hom_id, NatTrans.leftDerived_id]

def leftBernsteinIdentity (n : ℕ) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    PairHecke.bernsteinDerived (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite Q.compactPairRestriction P.preservesBracket
      Q.ambient_preservesBracket n ≅ (r).leftBernstein n := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  let G : Representations.{0} Q.ambientPair ⥤ Representations.{0} P.pairCoordinates :=
    (r).bernstein
  let _ : G.Additive := (r).bernstein_additive
  exact deriveLeftIso (G := G) (bernsteinComparison Q ha hb) n

/-- The normalization uses the determinant of the positive radical. -/
def leftInductionIdentity (n : ℕ) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    Q.leftCohomologicalInductionFunctor (D).summand (D).internal (D).finite
      (S).summand (S).internal (S).finite n ≅ leftInduction Q ha hb n := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  exact Functor.isoWhiskerLeft _ (leftBernsteinIdentity Q ha hb n) ≪≫
    Functor.isoWhiskerRight (normalizedInductionIdentity Q hb) _

end ClassicalFPP.ABPTV
