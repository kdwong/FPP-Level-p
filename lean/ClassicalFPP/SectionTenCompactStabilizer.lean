import ClassicalFPP.SectionTenCompactFactors
import ClassicalFPP.SectionTenProductRestriction
import ClassicalFPP.SectionTenExtendedCharacter

/-! The product parabolic with the compact stabilizer in product coordinates. -/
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
variable {F} (b : CompactFactors F) (hU : AlgebraicPointsSeparate (ℂ ⊗[ℝ] U))
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℝ I]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I))
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "f" => productRestriction (CompactFactors.a b) (ProperThetaStableParabolic.restriction Q)
local notation "hS" => productRestriction_surjective (CompactFactors.a b) (ProperThetaStableParabolic.restriction Q)
  (ProperThetaStableParabolic.restriction_surjective Q)
local notation "t" => grading F.e Q.C D Q.grading 0

include hU in
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] n)] in
theorem first_coact (x : L) :
    R.adjoint.coact (firstInclusion F.e x) =
      TensorProduct.map (firstInclusion F.e).toLinearMap
        (b.a.toAlgEquiv.toAlgHom.comp (productCoordinateInl A B).toAlgHom).toLinearMap
        (P.adjoint.coact x) := by
  apply tensor_eq_of_algebraicPoints hU
  intro p
  rw [LinearMap.tensorComponent_map]
  let q := p.comp (b.a.toBialgHom.comp (productCoordinateInl A B)).toAlgHom
  change atPoint p R.adjoint (F.e.symm (x,0)) =
    F.e.symm (atPoint q P.adjoint x,0)
  apply F.e.injective
  change F.e (atPoint p R.adjoint (F.e.symm (x,0))) = F.e (F.e.symm (atPoint q P.adjoint x,0))
  rw [b.components,LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
  simp only [map_zero]
  rfl

include hU in
theorem restriction_kernel :
    RingHom.ker (f).toAlgHom.toRingHom = rationalStabilizerIdeal R.adjoint.coact (t).val := by
  have ht : (t).val = firstInclusion F.e Q.grading.val := by
    apply F.e.injective
    change F.e (t).val = F.e (F.e.symm (Q.grading.val,0))
    rw [grading_val]
    exact (F.e.apply_symm_apply _).symm
  rw [ht]
  refine productRestriction_kernel b.a Q.restriction Q.restriction_surjective P.adjoint.coact
    R.adjoint.coact (firstInclusion F.e).toLinearMap ?_ Q.grading.val
    (b.first_coact hU Q.grading.val) Q.restriction_kernel
  intro x y h
  exact congrArg Prod.fst (F.e.symm.injective (show F.e.symm (x,0) = F.e.symm (y,0) from h))

/-- The parabolic determined by the given grading on the first factor
and zero on the second factor. -/
def extended : ProperThetaStableParabolic R (ℂ ⊗[ℝ] (I ⊗[ℝ] B)) :=
  F.extend Q D (f) (hS) (b.restriction_kernel hU Q D)

set_option maxHeartbeats 330000 in
theorem factors : ParabolicFactors F Q (b.extended hU Q D) :=
  ⟨F.parabolic_mem Q D,F.levi_mem Q D,F.radical_mem Q D⟩

end CompactFactors
end ClassicalFPP.SectionTen
