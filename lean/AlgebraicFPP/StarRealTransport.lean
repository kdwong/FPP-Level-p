import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.RetainedAdjointHarishChandraTransport
import AlgebraicFPP.CartanLieIsomorphism

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}

namespace RealMatrixCoordinates
variable {B h : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing h] [LieAlgebra ℝ h]
  [FiniteDimensional ℝ h] [IsSemisimple ℝ h] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {Q : CartanPair B h}

/-- The orthogonal coordinates, including the real conjugation, transfer
to any Cartan pair with isomorphic real Lie algebra. -/
theorem exists_of_real_equiv (e : g ≃ₗ⁅ℝ⁆ h) (M : RealMatrixCoordinates Q n) :
    Nonempty (RealMatrixCoordinates P n) := by
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv e P.theta Q.theta P.isCartan Q.isCartan
  let E := complexificationLieEquiv f
  have ht (x : ℂ ⊗[ℝ] g) : E (complexificationLieEquiv P.theta x) =
      complexificationLieEquiv Q.theta (E x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c y => simp only [E,complexificationLieEquiv_tmul,hf]
    | add _ _ hi hj => simp only [map_add,hi,hj]
  have hr (x : ℂ ⊗[ℝ] g) : E (complexificationConjugation g x) =
      complexificationConjugation h (E x) :=
    (complexificationConjugation_complexificationLieHom f.toLieHom x).symm
  refine ⟨E.trans M.phi, ?_, ?_⟩
  · intro x
    rw [LieEquiv.trans_apply,LieEquiv.trans_apply,ht,M.theta]
  · intro x
    rw [LieEquiv.trans_apply,LieEquiv.trans_apply,hr,M.real]

end RealMatrixCoordinates
end ClassicalFPP.SectionEight
