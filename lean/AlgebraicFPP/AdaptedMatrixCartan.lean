import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixRealFormCartan
import AlgebraicFPP.CartanLieIsomorphism
import ClassicalFPP.RetainedAdjointHarishChandraTransport

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

local notation "gc" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
variable [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A g)

/-- In real matrix coordinates the Cartan involution supplied by
the negative adjoint need not initially be the one prescribed by the
Cartan pair. A real change of Lie algebra coordinates makes them agree. -/
theorem adapted_matrix_real_form
    (ρ : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective ρ)
    (hstar : ∀ x, ∃ y, ρ y = -(ρ x)ᴴ)
    (F : Matrix I I ℂ → Matrix I I ℂ)
    (hF : ∀ M, F (-Mᴴ) = -(F M)ᴴ)
    (hr : ∀ X, ρ (σ X) = -(F (ρ X))ᴴ) :
    ∃ E : (gc) ≃ₗ⁅ℂ⁆ (gc),
      (∀ X, ρ (E (complexificationLieEquiv P.theta X)) = F (ρ (E X))) ∧
      (∀ X, ρ (E (σ X)) = -(F (ρ (E X)))ᴴ) := by
  have hs (X Y : gc) (h : ρ Y = -(ρ X)ᴴ) : ρ (σ Y) = -(ρ (σ X))ᴴ := by
    rw [hr,h,hF,hr]
  obtain ⟨θ,hθ,he⟩ := matrix_real_form_cartan ρ hi hstar hs
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv
    LieEquiv.refl P.theta θ P.isCartan hθ
  let E := complexificationLieEquiv f
  have ht (x : gc) :
      E (complexificationLieEquiv P.theta x) = complexificationLieEquiv θ (E x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c y => simp only [E,complexificationLieEquiv_tmul,hf]
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  refine ⟨E,fun X ↦ ?_,fun X ↦ ?_⟩
  · rw [ht,he,hr,conjTranspose_neg,conjTranspose_conjTranspose,neg_neg]
  · have hc : E (σ X) = σ (E X) :=
      (complexificationConjugation_complexificationLieHom f.toLieHom X).symm
    rw [hc,hr]

end Complexification
end ClassicalFPP.ABPTV
