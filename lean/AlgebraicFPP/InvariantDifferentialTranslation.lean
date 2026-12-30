import SharedGK.Modules.Basic
import AlgebraicFPP.InvariantDifferentials

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A}
  {a x : A} {b y : B}

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hb : AlgebraicPointsSeparate B) (hc : ∀ e : B, e*e = e → e = 0 ∨ e = 1)

variable (r : A →ₐ[ℂ] B)
  (h₁ : ∀ a, Coalgebra.counit (R := ℂ) (r a) = Coalgebra.counit a)
  (hd : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) a, D.val (r a) = r ((j D).val a))

theorem derivative_translation (D : AlgebraicGroupLieAlgebra ℂ A)
    (p : Points A) (x : A) :
    D.val (leftTranslate p x) = leftTranslate p (D.val x) := by
  change D.val (LinearMap.tensorComponent p.ofConv.toLinearMap
    (TensorProduct.comm ℂ A A (Coalgebra.comul x))) =
    LinearMap.tensorComponent p.ofConv.toLinearMap
      (TensorProduct.comm ℂ A A (Coalgebra.comul (D.val x)))
  rw [D.property]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    simp only [TensorProduct.comm_tmul,LinearMap.lTensor_tmul,LinearMap.tensorComponent_tmul,
      map_smul]
    exact map_smul D.val.toLinearMap (p.ofConv.toLinearMap a) b

private theorem translate_residue (p : Points A) (x : A) :
    Coalgebra.counit (R := ℂ) (leftTranslate p x) = p.ofConv x :=
  (leftTranslate_eval p 1 x).trans (by rw [mul_one])

include hb hc h₁ hd in
theorem translate_pullback (p : Points B) (a : A) :
    leftTranslate p (r a) = r (leftTranslate (toConv (p.ofConv.comp r)) a) := by
  let q : Points A := toConv (p.ofConv.comp r)
  let f := fun a ↦ leftTranslate p (r a) - r (leftTranslate q a)
  apply sub_eq_zero.mp
  change f a = 0
  apply zero_of_invariant_derivations hb hc f _ _ a
  · intro x
    dsimp only [f]
    rw [map_sub,h₁,translate_residue,translate_residue]
    exact sub_self _
  · intro D x
    refine ⟨(j D).val x,?_⟩
    dsimp only [f]
    rw [map_sub,derivative_translation,hd,hd,derivative_translation]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
