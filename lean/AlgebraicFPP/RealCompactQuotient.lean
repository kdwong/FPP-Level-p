import AlgebraicFPP.ReductiveLevis

/-! Linear reductivity for a closed subgroup defined over the compact real form. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule CompactHecke SectionTen

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A) (p : A →ₐc[ℝ] B)

local notation "r" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) p

include K in
/-- Complexification of a closed subgroup of the real compact group.
No connectedness assumption is needed. -/
theorem real_quotient_reductive (hs : Function.Surjective (r)) :
    IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B) := by
  letI : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B) := Algebra.FiniteType.of_surjective (r).toAlgHom hs
  have hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B) :=
    fun _ _ he ↦ (affine (ℂ ⊗[ℝ] B)).separates fun q ↦ he q.ofConv
  refine K.subgroup_reductive hp (CoordinateConjugation.complexification B) (r) hs ?_
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul z a =>
    change (CoordinateConjugation.complexification B).equiv (z ⊗ₜ[ℝ] p a) =
      (r) ((CoordinateConjugation.complexification A).equiv (z ⊗ₜ[ℝ] a))
    rw [CoordinateConjugation.complexification_tmul, CoordinateConjugation.complexification_tmul]
    rfl

end ClassicalFPP.ABPTV.CompactRealization
