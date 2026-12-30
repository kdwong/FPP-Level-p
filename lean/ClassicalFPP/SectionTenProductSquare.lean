import ClassicalFPP.SectionTenCompactFactors
import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.SectionTenProductRestriction
import ClassicalFPP.PairHeckeRestriction

/-! The compact restrictions for an ordered pair of factors. -/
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
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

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
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I))
  (Q' : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
  (hres : Q'.restriction = productRestriction b.a Q.restriction)

local notation "J₁" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "Tg" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "ιJ" => BialgEquiv.refl ℂ (J₁)
local notation "r₀" => productPairCoordinates_restrictFirst P.pairCoordinates S.pairCoordinates
  Q.compactPairRestriction


theorem identify : Identifies (A := J) (B := K) (G) R.pairCoordinates b.a F.e :=
  ⟨b.tangent,b.adjoint⟩

include hres in
theorem restriction_square :
    (ιJ).toBialgHom.comp (r₀).coordinate =
      Q'.compactPairRestriction.coordinate.comp b.a.toBialgHom := by
  apply DFunLike.ext
  intro z
  change (r₀).coordinate z = Q'.restriction (b.a z)
  rw [hres]
  change (r₀).coordinate z = (r₀).coordinate (b.a.symm (b.a z))
  rw [BialgEquiv.symm_apply_apply]

set_option maxHeartbeats 465000 in
include hres in
theorem ambient : Identifies (A := J₁) (B := J₁) (Tg) Q'.ambientPair (ιJ) F.e := by
  refine Identifies.restricted (A := J) (B := K) (A' := J₁) (B' := J₁)
    (g := (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) (h := ℂ ⊗[ℝ] n) (P := G) (Q := R.pairCoordinates)
    (P' := Tg) (Q' := Q'.ambientPair) (a := b.a) (j := F.e)
    b.identify (r₀) Q'.compactPairRestriction (ιJ) ?_
  apply DFunLike.ext
  intro z
  change (r₀).coordinate z = Q'.restriction (b.a z)
  rw [hres]
  change (r₀).coordinate z = (r₀).coordinate (b.a.symm (b.a z))
  rw [BialgEquiv.symm_apply_apply]

end CompactFactors
end ClassicalFPP.SectionTen
