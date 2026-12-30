import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCompactCartan
import AlgebraicFPP.CompactRootTriples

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


variable [P.pairCoordinates.Presentation]

theorem conjugate_compactDiagonal
    (hr : ∀ X : P.k, M.φ (σ X.val) = -(M.φ X.val)ᴴ)
    (X : M.compactDiagonal P) :
    ∃ Y : M.compactDiagonal P, Y.val.val = σ X.val.val := by
  refine ⟨⟨P.compactLieConjugation X.val,?_⟩,rfl⟩
  intro i j hij
  change M.φ (σ X.val.val) i j = 0
  have hd : X.val.val ∈ M.diagonal := X.property
  rw [hr,Matrix.neg_apply,Matrix.conjTranspose_apply,hd j i hij.symm,star_zero,neg_zero]

/-- Compact weight data for a special linear real form presented in a
basis diagonalizing a regular compact element. -/
theorem compact_data
    (hr : ∀ X : P.k, M.φ (σ X.val) = -(M.φ X.val)ᴴ)
    (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (U : M.compactDiagonal P)
    (hu : Function.Injective fun i ↦ (M.φ U.val.val i i).re) :
    ∃ D : CompactWeightData P, D.h = M.compactDiagonal P ∧
      D.positiveElement.val = U.val ∧ D.HasKillingNorm := by
  letI := M.compact_cartan P U hu
  have hs := M.conjugate_compactDiagonal P hr
  exact CompactFactor.compact_data (M.compactDiagonal P) hs hp hk U
    (M.compact_regular P U hu) (CompactFactor.imaginary_triples (M.compactDiagonal P) hs)

end MatrixRealization
end ClassicalFPP.SectionNine
