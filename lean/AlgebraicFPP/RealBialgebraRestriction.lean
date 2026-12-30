import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarExtensionSquare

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

open scoped ComplexConjugate
open CoordinateConjugation
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

/-- Descent of a bialgebra morphism intertwining the two real forms. -/
theorem real_bialgebra_map (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (hf : ∀ x, (complexification B).equiv (f x) = f ((complexification A).equiv x)) :
    ∃ r : A →ₐc[ℝ] B, Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r = f := by
  obtain ⟨r,hr⟩ := real_algebra_map f.toAlgHom hf
  have hg (a : A) : (1 : ℂ) ⊗ₜ[ℝ] r a = f (1 ⊗ₜ[ℝ] a) := hr a
  have hc (a : A) : Coalgebra.counit (R := ℝ) (r a) = Coalgebra.counit a := by
    apply Complex.ofReal_injective
    rw [← counit_real,← counit_real,hg,CoalgHomClass.counit_comp_apply]
  have hm (a : A) : TensorProduct.map r.toLinearMap r.toLinearMap (Coalgebra.comul a) =
      Coalgebra.comul (R := ℝ) (r a) := by
    apply square_injective
    rw [square_map f.toCoalgHom.toLinearMap r.toLinearMap hr,
      ← comul_real,← comul_real,hg]
    exact CoalgHomClass.map_comp_comul_apply f _
  let g := BialgHom.ofAlgHom r (AlgHom.ext hc) (AlgHom.ext hm)
  let u := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) g
  refine ⟨g,?_⟩
  apply DFunLike.ext
  intro x
  change u x = f x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z a =>
    rw [show z ⊗ₜ[ℝ] a = z • ((1 : ℂ) ⊗ₜ[ℝ] a) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (z • ·) (hg a)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
