import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.SphericalActiveConjugation
import ClassicalFPP.SphericalActiveIndividualGrading

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I


namespace CompactInduction
open ActiveBlock
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable (Γ : PairConjugation P)

private def linearRealPart :
    (Full) →ₗ⁅ℂ⁆ (Full) where
  toFun X := L (Γ.lie (L.symm (conjugateEntries X)))
  map_add' X Y := by rw [entries_add,map_add,map_add,map_add]
  map_smul' z X := by
    change L (Γ.lie (L.symm (conjugateEntries (z • X)))) =
      z • L (Γ.lie (L.symm (conjugateEntries X)))
    rw [entries_smul,map_smul,map_smulₛₗ,starRingEnd_self_apply,map_smul]
  map_lie' {X Y} := by rw [entries_lie,L.symm.map_lie,Γ.bracket,L.map_lie]

/-- Removing entrywise conjugation from a real structure gives a complex
linear Lie automorphism. -/
def realAutomorphism : (Full) ≃ₗ⁅ℂ⁆ (Full) :=
  LieEquiv.ofBijective (linearRealPart L Γ)
    (L.bijective.comp (Γ.lie.bijective.comp
      (L.symm.bijective.comp entries_involutive.bijective)))

theorem realAutomorphism_apply (X : Full) :
    realAutomorphism L Γ X = L (Γ.lie (L.symm (conjugateEntries X))) := rfl

/-- A real splitting of the diagonal projections suffices for reality of
the parabolic and of its normalized exponents. -/
theorem upperBlocks_real
    (h : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j)) (Z : upperBlocks L) :
    ∃ U : upperBlocks L, Γ.lie Z.val = U.val ∧
      ∀ j, blockCharacter L U.val j = conj (blockCharacter L Z.val j) := by
  let e := realAutomorphism L Γ
  have he (j : I) : e (axis T j) = axis T j := by
    rw [show e = realAutomorphism L Γ from rfl,realAutomorphism_apply,entries_axis,
      h,L.apply_symm_apply]
  have hZ : e (conjugateEntries (L Z.val)) = L (Γ.lie Z.val) := by
    rw [show e = realAutomorphism L Γ from rfl,realAutomorphism_apply,entries_involutive _,
      L.symm_apply_apply]
  have hm : Γ.lie Z.val ∈ upperBlocks L := by
    change L (Γ.lie Z.val) ∈ triangular n T
    rw [← hZ]
    exact triangular_stable e he _ (entries_triangular Z.property)
  refine ⟨⟨_,hm⟩,rfl,fun j ↦ ?_⟩
  change ActiveBlock.diagonal (L (Γ.lie Z.val)) j = conj (ActiveBlock.diagonal (L Z.val) j)
  rw [← hZ,diagonal_permutation e (Equiv.refl _) he]
  exact entries_diagonal _ j

end CompactInduction
end SectionNine
end ClassicalFPP
