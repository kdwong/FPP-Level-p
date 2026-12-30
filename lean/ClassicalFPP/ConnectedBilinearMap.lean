import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Equivariance of bilinear maps of rational modules for connected groups. -/
noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {B V W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- A bilinear map intertwining the differentials of rational actions
of a connected group intertwines the group actions. -/
theorem bilinear_equivariant_of_connected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (e : TauCeti.Comodule ℂ B U) (b : V →ₗ[ℂ] W →ₗ[ℂ] U)
    (hb : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v w,
      b (LinearMap.tensorComponent (tangentFunctional B D) (c.coact v)) w +
        b v (LinearMap.tensorComponent (tangentFunctional B D) (d.coact w)) =
      LinearMap.tensorComponent (tangentFunctional B D) (e.coact (b v w)))
    (p : B →ₐ[ℂ] ℂ) (v : V) (w : W) :
    b (atPoint p c v) (atPoint p d w) = atPoint p e (b v w) := by
  letI := c
  letI := d
  letI := tensor ℂ B V W
  letI := e
  let f := TensorProduct.lift b
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (z : V ⊗[ℂ] W) :
      f (lieAction (B := B) (V ⊗[ℂ] W) D z) = lieAction U D (f z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul x y =>
      change f (coactComponent (tangentFunctional B D) (x ⊗ₜ[ℂ] y)) = _
      rw [differential_tensor,map_add]
      exact hb D x y
  have hi := colinear_of_lieIntertwining_of_connected hB hconn f hd
  have he := atPoint_natural p f hi (v ⊗ₜ[ℂ] w)
  rw [atPoint_tensor p c d] at he
  exact he.symm

end ClassicalFPP.RationalComodule
