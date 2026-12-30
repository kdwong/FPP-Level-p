import SharedGK.Modules.Basic
import AlgebraicFPP.AdaptedMatrixCartan
import AlgebraicFPP.MatrixAlternatives
import AlgebraicFPP.LinearTraceProjection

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
open SectionSix SectionNine
local notation "gc" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
variable [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A g)

/-- The traceless matrix algebra is stable under the negative adjoint.
The conjugation formula alone determines the required Cartan coordinates. -/
theorem adapted_typeA [Nonempty I]
    (M : MatrixRealization (ℂ ⊗[ℝ] g) I)
    (F : Matrix I I ℂ → Matrix I I ℂ)
    (hF : ∀ X, F (-Xᴴ) = -(F X)ᴴ)
    (hr : ∀ X, M.φ (σ X) = -(F (M.φ X))ᴴ) :
    ∃ N : MatrixRealization (ℂ ⊗[ℝ] g) I,
      (∀ X, N.φ (complexificationLieEquiv P.theta X) = F (N.φ X)) ∧
      (∀ X, N.φ (σ X) = -(F (N.φ X))ᴴ) := by
  have hs (X : gc) : ∃ Y, M.φ Y = -(M.φ X)ᴴ := by
    apply M.contains_trace_kernel
    rw [trace_neg,trace_conjTranspose,M.trace_phi,star_zero,neg_zero]
  obtain ⟨E,ht,hc⟩ := adapted_matrix_real_form P M.φ M.injective hs F hF hr
  refine ⟨⟨M.φ.comp E.toLieHom,M.injective.comp E.injective,?_⟩,ht,hc⟩
  intro i j hij
  obtain ⟨Y,hY⟩ := M.units i j hij
  obtain ⟨X,rfl⟩ := E.surjective Y
  exact ⟨X,hY⟩

/-- The negative transpose in paired coordinates. The signs are
constant one for the split real form and alternate between the two
isotropic summands for the quaternionic form. -/
def pairedTranspose (r : I → I) (e : I → ℂ) (X : Matrix I I ℂ) :
    Matrix I I ℂ := fun i j ↦ -(e i * e j * X (r j) (r i))

theorem pairedTranspose_star (r : I → I) (e : I → ℂ) (he : ∀ i, star (e i) = e i)
    (X : Matrix I I ℂ) :
    pairedTranspose r e (-Xᴴ) = -(pairedTranspose r e X)ᴴ := by
  ext i j
  simp only [pairedTranspose,Matrix.neg_apply,conjTranspose_apply,star_neg,star_mul,he,mul_neg,neg_neg]
  ring

theorem signature_selfAdjoint (p q : ℕ) :
    (unitarySignatureMatrix p q)ᴴ = unitarySignatureMatrix p q := by
  ext i j
  change star ((fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0
    (-1 : Matrix (Fin q) (Fin q) ℂ)) (finSumFinEquiv.symm j) (finSumFinEquiv.symm i)) =
      (fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0
        (-1 : Matrix (Fin q) (Fin q) ℂ)) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.one_apply,eq_comm]

theorem signature_star (p q : ℕ) (X : UnitaryMatrixLie p q) :
    unitarySignatureMatrix p q * (-Xᴴ) * unitarySignatureMatrix p q =
      -(unitarySignatureMatrix p q * X * unitarySignatureMatrix p q)ᴴ := by
  rw [conjTranspose_mul,conjTranspose_mul,signature_selfAdjoint,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc]

end Complexification
end ClassicalFPP.ABPTV
