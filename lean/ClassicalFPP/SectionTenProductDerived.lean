import ClassicalFPP.SectionTenProductZuckerman
import ClassicalFPP.SectionTenProductSquare
import ClassicalFPP.SectionTenZuckermanTransport
import ClassicalFPP.SectionTenPairMap

/-! Exterior tensor products and the derived Zuckerman functor. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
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


/-- The Zuckerman functor at the extended compact subgroup acts in the
first factor in every degree. -/
def derived (Y : Representations.{0} S.pairCoordinates) (hY : HasFiniteMultiplicities Y.coaction)
    (W : Representations.{0} Q.ambientPair) (i : ℕ) :
    b.identify.pull hU (productPairTensor P.pairCoordinates S.pairCoordinates hJ
      (((DX) i).obj W) Y) ≅
    ((DT) i).obj ((u₀).pull hJ₁
      (productPairTensor Q.ambientPair S.pairCoordinates hJ₁ W Y)) := by
  let α := b.identify.mapIso hU (productZuckerman S Q hA hB hI hJ hJ₁ hb Y hY W i)
  let β := Identifies.derived (A := J) (B := K) (A' := J₁) (B' := J₁)
      (g := (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) (h := ℂ ⊗[ℝ] n)
      (P := G) (Q := R.pairCoordinates) (P' := Tg) (Q' := Q'.ambientPair)
      (a := b.a) (j := F.e) b.identify hU (r₀) Q'.compactPairRestriction (ιJ) (by
        apply DFunLike.ext
        intro z
        change (r₀).coordinate z = Q'.restriction (b.a z)
        rw [hres]
        change (r₀).coordinate z = (r₀).coordinate (b.a.symm (b.a z))
        rw [BialgEquiv.symm_apply_apply])
      (u₀) hJ₁ (full_bracket (P := P) S) (product_bracket S Q)
      R.preservesBracket Q'.ambient_preservesBracket i
      (productPairTensor Q.ambientPair S.pairCoordinates hJ₁ W Y)
  exact α ≪≫ β

end CompactFactors
end ClassicalFPP.SectionTen
