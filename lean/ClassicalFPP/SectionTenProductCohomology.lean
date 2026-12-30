import ClassicalFPP.SectionTenProductDerived
import ClassicalFPP.SectionTenProductNormalized

/-! Normalized cohomological induction commutes with taking an exterior product. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [R.pairCoordinates.Presentation] {P : CartanPair A g} [P.pairCoordinates.Presentation] {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


open RationalComodule
variable (F : RealFactors R P S)
local notation "K" => ℂ ⊗[ℝ] U
local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "G" => productPairCoordinates P.pairCoordinates S.pairCoordinates


namespace CompactFactors
variable {F} (b : CompactFactors F)
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]
  (Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) [Q'.ambientPair.Presentation]
  (hres : Q'.restriction = productRestriction b.a Q.restriction)

local notation "J₁" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J₁)
local notation "r₀" => productPairCoordinates_restrictFirst P.pairCoordinates S.pairCoordinates
  Q.compactPairRestriction

open CategoryTheory Representations
variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hI : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I)) (hU : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U))
  (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (hJ₁ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

local notation "u₀" => b.ambient Q Q' hres
local notation "DX" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "DT" => zuckermanDerived R.preservesBracket Q'.ambient_preservesBracket
  Q'.restriction.toCoalgHom.toLinearMap


include hA hB hI hb in
/-- If the first module is cohomologically induced in the middle
degree, its tensor product with a Harish-Chandra module is induced in
the middle degree of the extended parabolic. -/
theorem cohomological (a : ParabolicFactors F Q Q')
    (X : Representations.{0} P.pairCoordinates) (Y : Representations.{0} S.pairCoordinates)
    (hY : HasFiniteMultiplicities Y.coaction)
    (Z : Representations.{0} Q.leviPair) (μ : Module.Dual ℂ Q.C.h)
    (hμ : Q.HasLeviInfinitesimalCharacter Z μ)
    (hi : Q.IsCohomologicallyInduced Q.degree Z X) :
    Q'.IsCohomologicallyInduced Q'.degree
      ((a.levi_pair (u₀)).pull hJ₁ (productPairTensor Q.leviPair S.pairCoordinates hJ₁ Z Y))
      (b.identify.pull hU (productPairTensor P.pairCoordinates S.pairCoordinates hJ X Y)) := by
  rw [a.degree,Q'.isCohomologicallyInduced_iff_nonempty_iso_right]
  obtain ⟨e⟩ := (Q.isCohomologicallyInduced_iff_nonempty_iso_right _ _ _).mp hi
  obtain ⟨c⟩ := a.coinduced_iso (u₀) hJ₁ Z Y hA hB hI μ hμ
  let f := productPairTensorIso P.pairCoordinates S.pairCoordinates hJ e (Iso.refl Y)
  let d := b.derived Q Q' hres hA hB hI hU hJ hJ₁ hb Y hY
    (Q.normalizedCoinduced.{0,0,0} Z) Q.degree
  exact ⟨b.identify.mapIso hU f ≪≫ d ≪≫ ((DT) Q.degree).mapIso c⟩

end CompactFactors
end ClassicalFPP.SectionTen
