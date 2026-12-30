import ClassicalFPP.SectionTenCartanFactors
import ClassicalFPP.SectionTenCoordinateSwap
import ClassicalFPP.CanonicalProductPairTensor

/-! The algebraic compact actions for an ordered decomposition of a Cartan pair. -/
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


/-- The compact factors act on the two Lie summands by their given adjoint actions. -/
structure CompactFactors (F : RealFactors R P S) where
  a : (J) ≃ₐc[ℂ] (K)
  tangent : ∀ t, F.e (R.inclusion t) = (G).inclusion (coordinateTangentMap (A := J) (B := K) a.toBialgHom t)
  adjoint : ∀ (p : (K) →ₐ[ℂ] ℂ) x, F.e (atPoint p R.adjoint x) =
    atPoint (p.comp a.toAlgEquiv.toAlgHom) (G).adjoint (F.e x)

namespace CompactFactors
variable {F} (b : CompactFactors F)

/-- The two original compact groups acting on the original direct product. -/
def original (P : CartanPair A g) (S : CartanPair B h) :
    CompactFactors (RealFactors.original P S) where
  a := BialgEquiv.refl ℂ (J)
  tangent t := by
    change productComplexificationLieEquiv g h
      ((productComplexificationLieEquiv g h).symm ((productPairCoordinates P.pairCoordinates S.pairCoordinates).inclusion t)) =
        (productPairCoordinates P.pairCoordinates S.pairCoordinates).inclusion (coordinateTangentMap (A := J) (B := J) (BialgHom.id ℂ (J)) t)
    rw [LieEquiv.apply_symm_apply,coordinateTangentMap_id]
    rfl
  adjoint p x := by
    let _ := (productCartanPair P S).adjoint
    let _ := (productPairCoordinates P.pairCoordinates S.pairCoordinates).adjoint
    let T := transportHom (productPairCoordinates P.pairCoordinates S.pairCoordinates).adjoint (productComplexificationLieEquiv g h).toLinearEquiv
    exact (atPoint_natural p T.toLinearMap T.map_coact x).symm

theorem components (p : (K) →ₐ[ℂ] ℂ) (x : N) :
    F.e (atPoint p R.adjoint x) =
      (atPoint (p.comp (b.a.toBialgHom.comp (productCoordinateInl A B)).toAlgHom)
        P.adjoint (F.e x).1,
       atPoint (p.comp (b.a.toBialgHom.comp (productCoordinateInr A B)).toAlgHom)
        S.adjoint (F.e x).2) := by
  rw [b.adjoint,product_adjoint_atPoint]
  rfl

end CompactFactors
end ClassicalFPP.SectionTen
