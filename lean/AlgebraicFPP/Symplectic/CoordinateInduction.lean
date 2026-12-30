import AlgebraicFPP.Symplectic.CoordinateCoinduction
import AlgebraicFPP.Symplectic.CoordinateNormalized
import ClassicalFPP.SectionTenZuckermanTransport
import ClassicalFPP.SectionTenPairMap

/-! Invariance of normalized right cohomological induction under
isomorphisms of pairs carrying one parabolic to the other. -/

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


variable (hL : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hI : AlgebraicPointsSeparate I) (hJ : AlgebraicPointsSeparate J)
  (Z : Representations.{0} R.leviPair)
local notation "Z₁" => d.on_levi.pull hJ Z

include hI in
theorem normalized_coinduction :
    Nonempty (d.ambient.pull hJ (R.normalizedCoinduced.{0,0,0} Z) ≅
      U.normalizedCoinduced.{0,0,0} (Z₁)) := by
  have hm := d.ambient.pull_coinduced hJ d.on_parabolic hI R.q.incl U.q.incl
    d.parabolic_eq (R.normalizedCoinduced_isCoinduced.{0,0,0} Z)
  exact normalized_iso U (d.normalized_inflation hJ Z) hm

include hI in
/-- All derived degrees commute with this coordinate change. -/
theorem right_induction (n : ℕ) :
    Nonempty (d.full.pull hL (R.rightCohomologicalInduction n Z) ≅
      U.rightCohomologicalInduction n (Z₁)) := by
  obtain ⟨c⟩ := d.normalized_coinduction hI hJ Z
  let e := d.full.derived hL R.compactPairRestriction U.compactPairRestriction
    d.subgroup d.square d.ambient hJ P.preservesBracket R.ambient_preservesBracket
    S.preservesBracket U.ambient_preservesBracket n (R.normalizedCoinduced.{0,0,0} Z)
  exact ⟨e ≪≫ (Representations.zuckermanDerived S.preservesBracket
    U.ambient_preservesBracket U.restriction.toCoalgHom.toLinearMap n).mapIso c⟩

end ParabolicCoordinates
end ClassicalFPP
