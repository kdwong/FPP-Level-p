import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianSphericalRow

noncomputable section
open scoped Classical TensorProduct Matrix
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation) {n : ℕ}


namespace SectionNine
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ

/-- The complexification of the real group of complex matrices has
two summands. In the coordinates given by the matrix and its conjugate,
the real conjugation interchanges the summands and the compact Lie
algebra is the graph of the negative transpose. -/
theorem IsComplexRow.of_coordinates (Γ : PairConjugation P)
    (J : HC.{0} R.pair) (ν : Fin (n+1) → ℝ)
    (E : l ≃ₗ⁅ℂ⁆ M × M)
    (hconj : ∀ Z, E (Γ.lie Z) = (((E Z).2)ᴴᵀ, ((E Z).1)ᴴᵀ))
    (hK : ∀ X : M, E.symm (X,-Xᵀ) ∈ R.pair.embedding.range)
    (hχ : HasInfinitesimalCharacter
      (J.obj.lieAction.comp (E.symm.toLieHom.comp (LieHom.inl ℂ M M)))
      (matrixShiftedCartanCharacter (n+1) (lowerCartanProjection (n+1))
        (fun i ↦ ((ν i / 2 : ℝ) : ℂ)))) :
    IsComplexRow R Γ J ν := by
  let j := E.symm.toLieHom.comp (LieHom.inl ℂ M M)
  have hj (X : M) : E (j X) = (X,0) := E.apply_symm_apply _
  refine ⟨j,?_,?_,hχ⟩
  · intro X Y
    apply E.injective
    change E ⁅Γ.lie (j X),j Y⁆ = E 0
    rw [LieEquiv.map_lie,hconj,hj,hj,map_zero]
    change (⁅(0 : M)ᴴᵀ,Y⁆,⁅Xᴴᵀ,(0 : M)⁆) = (0,0)
    simp
  · intro X
    have hp : j X + Γ.lie (j (-Xᴴ)) = E.symm (X,-Xᵀ) := by
      apply E.injective
      change E (j X + Γ.lie (j (-Xᴴ))) = E (E.symm (X,-Xᵀ))
      rw [map_add,hconj,hj,hj,E.apply_symm_apply]
      simp
    rw [hp]
    exact hK X

end SectionNine
end ClassicalFPP
