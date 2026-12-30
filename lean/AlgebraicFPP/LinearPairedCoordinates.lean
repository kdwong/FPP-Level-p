import SharedGK.Modules.Basic
import AlgebraicFPP.LinearPairedEntries
import AlgebraicFPP.LinearCompactWeightData

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype I] [DecidableEq I]
  (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g

namespace MatrixRealization
variable (M : MatrixRealization (ℂ ⊗[ℝ] g) I)


variable {n : ℕ} (v : (Fin n → ℂ) → I → ℂ)

private theorem transfer_coordinates (H : LieSubalgebra ℂ P.k)
    (q : H ≃ₗ[ℂ] (Fin n → ℂ))
    (hw : ∀ X : H, M.φ X.val.val = Matrix.diagonal (v (q X)))
    (x : Fin n → ℂ) (D : CompactWeightData P)
    (hd : D.h = H) (hu : D.positiveElement.val = (q.symm x).val) :
    ∃ b : D.h ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ Y : D.h, M.φ Y.val.val = Matrix.diagonal (v (b Y))) ∧ b D.positiveElement = x := by
  subst H
  exact ⟨q,hw, q.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext hu)⟩

variable [P.pairCoordinates.Presentation]

theorem weights_of_coordinates
    (hr : ∀ X : P.k, M.φ (σ X.val) = -(M.φ X.val)ᴴ)
    (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (q : M.compactDiagonal P ≃ₗ[ℂ] (Fin n → ℂ))
    (hw : ∀ X : M.compactDiagonal P, M.φ X.val.val = Matrix.diagonal (v (q X)))
    (x : Fin n → ℂ) (hx : Function.Injective fun i ↦ (v x i).re) :
    ∃ D : CompactWeightData P, D.HasKillingNorm ∧
      ∃ b : D.h ≃ₗ[ℂ] (Fin n → ℂ),
        (∀ Y : D.h, M.φ Y.val.val = Matrix.diagonal (v (b Y))) ∧ b D.positiveElement = x := by
  have ht : Function.Injective fun i ↦ (M.φ (q.symm x).val.val i i).re := by
    simp_rw [hw,q.apply_symm_apply,Matrix.diagonal_apply_eq]
    exact hx
  obtain ⟨D,hD,hu,hn⟩ := M.compact_data P hr hp hk (q.symm x) ht
  exact ⟨D,hn,M.transfer_coordinates P v _ q hw x D hD hu⟩

end MatrixRealization
end ClassicalFPP.SectionNine
