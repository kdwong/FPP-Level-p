import SharedGK.Modules.Basic
import AlgebraicFPP.InvariantDifferentialConjugation
import AlgebraicFPP.InvariantDifferentialBialgebra
import AlgebraicFPP.RealBialgebraRestriction
import AlgebraicFPP.HCInflation
import AlgebraicFPP.CompactRealization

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

open CompactFactor
variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
  (K : CompactRealization A) (L : CompactRealization B)
  (ha : ∀ e : ℂ ⊗[ℝ] A, e*e = e → e = 0 ∨ e = 1)
  (hb : ∀ e : ℂ ⊗[ℝ] B, e*e = e → e = 0 ∨ e = 1)

include K L ha hb in
/-- A real isomorphism of compact tangent Lie algebras lifts to a
covering as soon as the invariant derivatives of the regular functions
are realized on the covering group. -/
theorem inflation_of_matching (j : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
      AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hj : ∀ D, j ((complexification B).tangent D) = (complexification A).tangent (j D))
    (h : ∀ a, ∃ b, Matches j a b) :
    ∃ p : Inflation A B, p.tangent = j := by
  obtain ⟨f,hf⟩ := bialgebra_map L.algebraicPoints hb h
  have hs : Function.Surjective (coordinateTangentMap f) := by
    intro x
    obtain ⟨y,rfl⟩ := j.surjective x
    exact ⟨y,hf y⟩
  have hi := injective_of_surjective_differential K.algebraicPoints ha f hs
  obtain ⟨u,hu⟩ := real_bialgebra_map f
    (conjugation_map L.algebraicPoints hb (complexification A) (complexification B) f
      (fun D ↦ by rw [hf,hf,hj]))
  have he (x : A) : f (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] u x := by rw [← hu]; rfl
  refine ⟨⟨u,?_,j,?_⟩,rfl⟩
  · intro x y hxy
    apply scalar_injective A
    apply hi
    rw [he,he,hxy]
  · intro T
    rw [hu,← coordinateTangentMap_functional,hf]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
