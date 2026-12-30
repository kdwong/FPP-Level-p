import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! An algebraic pullback preserving the group of points preserves the bialgebra structure. -/

noncomputable section
open WithConv
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

private theorem tensorPointPair (p q : B →ₐ[ℂ] ℂ) (x : B ⊗[ℂ] B) :
    p (LinearMap.tensorComponent q.toLinearMap x) =
      Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all ..) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    simp only [LinearMap.tensorComponent_tmul, map_smul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.lift_tmul, smul_eq_mul, mul_comm]

/-- Suppose the complex points of B separate its elements. An algebra
homomorphism from A to B whose pullback is a group homomorphism preserves
the counit and comultiplication. -/
def bialgHomOfPointHom (hB : AlgebraicPointsSeparate B) (f : A →ₐ[ℂ] B)
    (ρ : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ))
    (hρ : ∀ p, (ρ p).ofConv = p.ofConv.comp f) : A →ₐc[ℂ] B := by
  refine BialgHom.ofAlgHom f ?_ ?_
  · apply AlgHom.ext
    intro a
    have h := hρ (1 : WithConv (B →ₐ[ℂ] ℂ))
    rw [map_one] at h
    exact (AlgHom.congr_fun h a).symm
  · apply AlgHom.ext
    intro a
    change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul a) =
      Coalgebra.comul (f a)
    apply tensor_eq_of_algebraicPoints hB
    intro q
    apply hB
    intro p
    rw [tensorPointPair, tensorPointPair]
    have hm (x : A ⊗[ℂ] A) :
        Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all ..)
            (TensorProduct.map f.toLinearMap f.toLinearMap x) =
          Algebra.TensorProduct.lift (p.comp f) (q.comp f) (fun _ _ ↦ Commute.all ..) x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp only [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]; rfl
    rw [hm]
    have he :
        ((toConv (p.comp f) * toConv (q.comp f)) : WithConv (A →ₐ[ℂ] ℂ)).ofConv a =
          ((toConv p * toConv q) : WithConv (B →ₐ[ℂ] ℂ)).ofConv (f a) := by
      rw [← hρ (toConv p), ← hρ (toConv q), ← map_mul]
      exact AlgHom.congr_fun (hρ (toConv p * toConv q)) a
    simpa only [AlgHom.convMul_apply] using he

end ClassicalFPP.RationalComodule
