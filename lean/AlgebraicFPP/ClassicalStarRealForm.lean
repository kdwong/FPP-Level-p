import SharedGK.Modules.Basic
import AlgebraicFPP.AdaptedMatrixCartan
import AlgebraicFPP.MatrixAlternatives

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

open SectionSix
local notation "gc" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
variable [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P : CartanPair A g)

theorem matrixTheta_adjoint (c : I → Bool) (X : Matrix I I ℂ) :
    matrixTheta c (-Xᴴ) = -(matrixTheta c X)ᴴ := by
  ext i j
  cases hi : c i <;> cases hj : c j <;>
    simp [matrixTheta,hi,hj,rowSign]

/-- In the isotropic basis the equation defining the orthogonal Lie
algebra is stable under the negative conjugate transpose. -/
theorem orthogonal_adjoint_closed (r : I → I) (hr : Function.Involutive r)
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix r)) :
    -X.valᴴ ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix r) := by
  rw [mem_orthogonalPairingLieAlgebra_iff r hr]
  have h := (mem_orthogonalPairingLieAlgebra_iff r hr X.val).mp X.property
  intro i j
  simp only [Matrix.neg_apply,conjTranspose_apply,h j i,star_neg,neg_neg]

variable {n : ℕ}
local notation "r₀" => SectionEight.opposite (n := n)
local notation "s₀" => SectionEight.side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (r₀))

/-- For the quaternionic orthogonal real form the matrix rule for
conjugation gives coordinates for every choice of Cartan involution. -/
theorem adapted_star (φ : (gc) ≃ₗ⁅ℂ⁆ (L))
    (hr : ∀ X, (φ (σ X)).val = -matrixTheta (s₀) ((φ X).valᴴ)) :
    Nonempty (SectionEight.RealMatrixCoordinates P n) := by
  let ρ := (L).incl.comp φ.toLieHom
  have hi : Function.Injective ρ := Subtype.val_injective.comp φ.injective
  have hs (x : gc) : ∃ y, ρ y = -(ρ x)ᴴ := by
    let Y : L := ⟨-(φ x).valᴴ,
      orthogonal_adjoint_closed (r₀) SectionEight.opposite_twice (φ x)⟩
    refine ⟨φ.symm Y,?_⟩
    change (φ (φ.symm Y)).val = -(φ x).valᴴ
    rw [φ.apply_symm_apply]
  have he (X : gc) : ρ (σ X) = -(matrixTheta (s₀) (ρ X))ᴴ := by
    rw [← matrixTheta_adjoint]
    change (φ (σ X)).val = matrixTheta (s₀) (-(φ X).valᴴ)
    rw [hr]
    ext i j
    simp only [matrixTheta,Matrix.neg_apply,mul_neg]
  obtain ⟨E,ht,hc⟩ := adapted_matrix_real_form P ρ hi hs _ (matrixTheta_adjoint (s₀)) he
  refine ⟨E.trans φ,ht,fun X ↦ ?_⟩
  change ρ (E (σ X)) = -matrixTheta (s₀) ((ρ (E X))ᴴ)
  rw [hc,← matrixTheta_adjoint]
  ext i j
  simp only [matrixTheta,Matrix.neg_apply,mul_neg]

end Complexification
end ClassicalFPP.ABPTV
