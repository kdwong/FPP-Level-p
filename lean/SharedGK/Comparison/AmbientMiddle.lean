import SharedGK.Comparison.MiddleComparison
import ClassicalFPP.BernsteinZuckermanAmbientComparison

/-! The ambient comparison for the two algebraic pairs in the given parabolic. -/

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

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

local notation "D" => ambientBlocks ha P
local notation "S" => leviBlocks Q hb

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized compact comparison lifts to a natural isomorphism
on all modules for the ambient Lie algebra and the compact Levi. -/
theorem hasAmbientComparison : HasAmbientComparison Q ha hb hC hB := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (D).decidable
  letI := (S).decidable
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite
    (Q.compactLieAtLeviGroup_preservesBracket hC)
  intro ε
  exact Q.exists_bernsteinZuckermanMiddle_ambientNatIso
    (D).summand (D).internal (D).finite (S).summand (S).internal (S).finite hC hB
    (D).trivial (D).trivial_eq (S).trivial (S).trivial_eq ε

end ClassicalFPP.ABPTV
