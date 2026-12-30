import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-! Invariance of a rational bilinear pairing under a connected group. -/
noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- If the differential of a connected algebraic group preserves a
bilinear pairing of rational representations, then every algebraic point
preserves the pairing. -/
theorem bilinear_invariant_of_connected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (b : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hb : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v w,
      b (LinearMap.tensorComponent (tangentFunctional B D) (c.coact v)) w +
        b v (LinearMap.tensorComponent (tangentFunctional B D) (d.coact w)) = 0)
    (p : B →ₐ[ℂ] ℂ) (v : V) (w : W) : b (atPoint p c v) (atPoint p d w) = b v w := by
  letI := c
  letI := d
  letI := tensor ℂ B V W
  let e : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  letI := e
  let f := TensorProduct.lift b
  have hz (D : AlgebraicGroupLieAlgebra ℂ B) (z : ℂ) : lieAction (B := B) ℂ D z = 0 := by
    change LinearMap.tensorComponent (tangentFunctional B D) (z ⊗ₜ[ℂ] (1:B)) = 0
    have hn : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (D.val 1) = 0
      simp
    rw [LinearMap.tensorComponent_tmul,hn,zero_smul]
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (z : V ⊗[ℂ] W) :
      f (lieAction (B := B) (V ⊗[ℂ] W) D z) = lieAction ℂ D (f z) := by
    rw [hz]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | tmul x y =>
      change f (coactComponent (tangentFunctional B D) (x ⊗ₜ[ℂ] y)) = 0
      rw [differential_tensor,map_add]
      exact hb D x y
  have hi := colinear_of_lieIntertwining_of_connected hB hconn f hd
  have he := atPoint_natural p f hi (v ⊗ₜ[ℂ] w)
  have ht (z : ℂ) : atPoint p e z = z := by
    change LinearMap.tensorComponent p.toLinearMap (z ⊗ₜ[ℂ] (1:B)) = z
    simp
  rw [atPoint_tensor p c d,ht] at he
  exact he.symm

end ClassicalFPP.RationalComodule
