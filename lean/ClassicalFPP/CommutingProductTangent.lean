import ClassicalFPP.CommutingPointProduct
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.RationalTangent

/-! Differentiation of a product of commuting algebraic homomorphisms. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (f g : A →ₐc[ℂ] B)
local notation "p₀" => pointPullback (F := ℂ) f
local notation "q₀" => pointPullback (F := ℂ) g
variable (hB : AlgebraicPointsSeparate B)
  (h : ∀ p q : WithConv (B →ₐ[ℂ] ℂ),
    Commute (pointPullback (F := ℂ) f p) (pointPullback (F := ℂ) g q))

/-- At the identity the differential of a product of homomorphisms
is the sum of their differentials. -/
theorem tangent_commutingProduct (D : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap (commutingProduct f g hB h) D =
      coordinateTangentMap f D + coordinateTangentMap g D := by
  let l := tangentFunctional B D
  have ht (t : A ⊗[ℂ] A) :
      l (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom (fun _ _ ↦ Commute.all ..) t) =
        l (f (TensorProduct.rid ℂ A ((Coalgebra.counit (R := ℂ)).lTensor A t))) +
        l (g (TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A t))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add,hx,hy]
      exact add_add_add_comm ..
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
        TensorProduct.rid_tmul,TensorProduct.lid_tmul,map_smul,map_smul,map_smul,map_smul]
      change tangentFunctional B D (f x * g y) = _
      rw [tangentFunctional_mul,CoalgHomClass.counit_comp_apply,
        CoalgHomClass.counit_comp_apply,smul_eq_mul,smul_eq_mul,mul_comm _ (Coalgebra.counit y)]
      <;> rfl
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro a
  have hadd (X Y : AlgebraicGroupLieAlgebra ℂ A) :
      tangentFunctional A (X+Y) a = tangentFunctional A X a + tangentFunctional A Y a := by
    change Coalgebra.counit (R := ℂ) (X.val a + Y.val a) = _
    exact map_add _ _ _
  rw [hadd,coordinateTangentMap_functional,coordinateTangentMap_functional,
    coordinateTangentMap_functional]
  change l (commutingProduct f g hB h a) = l (f a) + l (g a)
  rw [commutingProduct_apply,ht,Coalgebra.lTensor_counit_comul,Coalgebra.rTensor_counit_comul]
  simp

end ClassicalFPP.CompactFactor
