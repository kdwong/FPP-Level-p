import AlgebraicFPP.Symplectic.CoordinateDegree
import AlgebraicFPP.Symplectic.CoordinateInduction
import SharedGK.Subquotients.Subquotients

/-! Subquotients of normalized cohomological induction in new coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

namespace ParabolicCoordinates
variable (d : ParabolicCoordinates R U)


theorem subquotient (hL : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hI : AlgebraicPointsSeparate I) (hJ : AlgebraicPointsSeparate J)
    {Z : Representations.{0} R.leviPair} {X : Representations.{0} P.pairCoordinates}
    (hs : Representations.IsSubquotient X (R.rightCohomologicalInduction R.degree Z)) :
    Representations.IsSubquotient (d.full.pull hL X)
      (U.rightCohomologicalInduction U.degree (d.on_levi.pull hJ Z)) := by
  rw [d.degree]
  obtain ⟨e⟩ := d.right_induction hL hI hJ Z R.degree
  obtain ⟨N,i,q,hi,hq⟩ := hs
  let F := d.full.equivalence hL
  letI : Mono i := Representations.mono_of_injective i hi
  letI : Epi q := Representations.epi_of_surjective q hq
  exact ⟨F.functor.obj N,F.functor.map i ≫ e.hom,F.functor.map q,
    Representations.injective_of_mono _,Representations.surjective_of_epi _⟩

end ParabolicCoordinates
end ClassicalFPP
