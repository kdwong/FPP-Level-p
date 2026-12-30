import AlgebraicFPP.Symplectic.FibreRealization

/-! Change of Lie coordinates on a graded family of matrix factors. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x})
local notation "A" => Matrix I I ℂ
local notation "B" => Matrix J J ℂ

variable {L N : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing N] [LieAlgebra ℂ N]
  (D : Realization L w) (f : N ≃ₗ⁅ℂ⁆ L)

def pull : Realization N w where
  matrix := D.matrix.comp f.toLieHom
  inj := D.inj.comp f.injective
  support X := D.support (f X)
  onto U h := by
    obtain ⟨X,hX⟩ := D.onto U h
    exact ⟨f.symm X,by change D.matrix (f (f.symm X)) = U; rw [f.apply_symm_apply,hX]⟩

theorem pull_inclusion (X : B) :
    f ((D.pull f).inclusion e X) = D.inclusion e X := by
  apply D.inj
  exact ((D.pull f).matrix_inclusion e X).trans (D.matrix_inclusion e X).symm

end ClassicalFPP.PolarRestriction.Fibre.Realization
