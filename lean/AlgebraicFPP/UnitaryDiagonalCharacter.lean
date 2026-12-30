import AlgebraicFPP.DiagonalCharacter
import AlgebraicFPP.UnitaryBlockDiagonal

/-! The angular character on a compact eigenline. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


/-- On a line stable under the compact inducing algebra,
the angular character is determined on the diagonal. -/
theorem angular_of_diagonal {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)
    (hh : ∀ T, ∃ z : ℂ, ρ (Q.leviPair.inclusion T) v = z • v)
    (hd : ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
      ρ (Q.leviPair.inclusion T) v = d.angularTrace 0 (diagonal b) • v)
    (X : Q.levi) (hX : ∃ T, Q.leviPair.inclusion T = X) :
    ρ X v = d.angularTrace 0 (C.lie X.val) • v := by
  obtain ⟨T,rfl⟩ := hX
  let L := C.lie.toLieHom.comp Q.ambientPair.inclusion
  have hi : Function.Injective L :=
    fun _ _ h ↦ Q.ambientPairPresentation.injective (C.lie.injective h)
  obtain ⟨S,hs⟩ := Q.block_diagonal (L T).diag
  have he := DiagonalCharacter.diagonal_action L hi Q.block_diagonal
    (ρ.comp Q.leviPair.inclusion) v hh T S hs
  change ρ (Q.leviPair.inclusion T) v = ρ (Q.leviPair.inclusion S) v at he
  have ht : C.lie (Q.leviPair.inclusion T).val = L T :=
    congrArg C.lie (DFunLike.congr_fun Q.levi_inclusion.1 T)
  rw [he,hd S _ hs,ht]
  simp [UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,Matrix.diag_apply]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
