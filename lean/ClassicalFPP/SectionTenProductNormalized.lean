import ClassicalFPP.SectionTenProductInflation
import ClassicalFPP.SectionTenProductCoinduction
import ClassicalFPP.SectionTenPairMap

/-! Normalized coinduction for the extended parabolic. -/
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
open RationalCoinduction
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  {F : RealFactors R P S} {Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)} [Q.ambientPair.Presentation]
  {Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B))} [Q'.ambientPair.Presentation]

local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "p₂" => (⊤ : LieSubalgebra ℂ (M))
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "Tp" => productParabolicPair Q.q (p₂) Q.parabolicPair (wholePair S.pairCoordinates)
local notation "Tl" => productPairCoordinates Q.leviPair S.pairCoordinates
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J)

namespace ParabolicFactors
variable (a : ParabolicFactors F Q Q') (u : Identifies (A := ℂ ⊗[ℝ] (I ⊗[ℝ] B)) (B := ℂ ⊗[ℝ] (I ⊗[ℝ] B))
    (productPairCoordinates Q.ambientPair S.pairCoordinates) Q'.ambientPair
    (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) F.e)

variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)

local notation "Z₀" => productPairTensor Q.leviPair S.pairCoordinates hJ Z Y
local notation "Z₁" => productPairTensor Q.parabolicPair (wholePair S.pairCoordinates) hJ
  (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y)
local notation "W₀" => productParabolicCoefficient Q.q (p₂) Q.parabolicPair
  (wholePair S.pairCoordinates) hJ (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y)


open CategoryTheory

/-- The isomorphism identifies the full rational coinduced module,
including the action of the possibly disconnected compact Levi. -/
theorem coinduced_iso
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hI : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I))
    (μ : Module.Dual ℂ Q.C.h) (hμ : Q.HasLeviInfinitesimalCharacter Z μ) :
    Nonempty (u.pull hJ (productPairTensor Q.ambientPair S.pairCoordinates hJ
      (Q.normalizedCoinduced.{0,0,0} Z) Y) ≅ Q'.normalizedCoinduced.{0,0,0} ((a.levi_pair u).pull hJ (Z₀))) := by
  obtain ⟨c⟩ := product_coinduction S Q hA hB hI hJ Z μ hμ Y
  have hw := a.normalized_inflation u hJ Z Y
  have hm := u.coinduced hJ (a.parabolic_pair u) (pq).incl Q'.q.incl a.image_inclusion
    (RationalCoinduction.isCoinduced.{0,0,0} (pq) (W₀) (product_bracket S Q))
  obtain ⟨e⟩ := normalized_iso Q' hw hm
  exact ⟨u.mapIso hJ c ≪≫ e⟩

end ParabolicFactors
end ClassicalFPP.SectionTen
