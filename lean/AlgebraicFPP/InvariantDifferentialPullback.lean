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

include hb hc in
/-- If every regular function admits a function with matching derivatives
then the correspondence is a morphism of algebras commuting with the
specified invariant derivations. -/
theorem algebra_map (h : ∀ a : A, ∃ b, Matches j a b) :
    ∃ r : A →ₐ[ℂ] B, (∀ a, Coalgebra.counit (R := ℂ) (r a) = Coalgebra.counit a) ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) a, D.val (r a) = r ((j D).val a) := by
  choose f hf using h
  let r : A →ₐ[ℂ] B :=
    { toFun := f
      map_one' := unique hb hc (hf _) matches_one
      map_mul' := fun a b ↦ unique hb hc (hf _) ((hf a).mul (hf b))
      map_zero' := unique hb hc (hf _) matches_zero
      map_add' := fun a b ↦ unique hb hc (hf _) ((hf a).add (hf b))
      commutes' := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
        exact unique hb hc (hf _) (matches_one.smul z) }
  exact ⟨r,fun a ↦ (hf a).residue.symm,fun D a ↦
    unique hb hc ((hf a).derivative D) (hf _)⟩

/-- A family of pairs of functions which is stable under the paired
derivations and has equal residues has matching derivatives of all orders. -/
theorem matches_of_family {ι : Type} (f : ι → A) (g : ι → B)
    (h : ∀ v, Coalgebra.counit (R := ℂ) (f v) = Coalgebra.counit (g v))
    (hd : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, ∃ w,
      (j D).val (f v) = f w ∧ D.val (g v) = g w)
    (v : ι) : Matches j (f v) (g v) := by
  intro w
  induction w generalizing v with
  | nil => exact h v
  | cons D w ih =>
    obtain ⟨t,ht,hu⟩ := hd D v
    change value j w ((j D).val (f v)) = value id w (D.val (g v))
    rw [ht,hu]
    exact ih t

end InvariantDifferentials
end ABPTV
end ClassicalFPP
