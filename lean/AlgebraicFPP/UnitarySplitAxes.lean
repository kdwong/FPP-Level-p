import AlgebraicFPP.Symplectic.BlockBasisChange
import AlgebraicFPP.UnitaryBlockFibre
import AlgebraicFPP.FibreBasisChange

/-! The split axes of a summand, ordered for the lower Cartan projection. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

open PolarRestriction
variable (k : Fin d.length)
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p + q)
local notation "M" => UnitaryMatrixLie p q
local notation "N" => Matrix (Fin (m)) (Fin (m)) ℂ

/-- The grading of an axis of the split basis. -/
def splitHeight (i : I) : ℝ := (Q.order i).1.val

/-- The reversed order on the split axes of one block identifies
its upper triangular Borel with the standard lower triangular one. -/
def splitAxes : Fin (m) ≃ {i // Q.splitHeight i = (k.val : ℝ)} := by
  refine Equiv.ofBijective
    (fun i ↦ ⟨Q.order.symm ⟨k,i.rev⟩,by rw [splitHeight,Q.order.apply_symm_apply]⟩)
    ⟨?_,?_⟩
  · intro i j h
    have he : (⟨k,i.rev⟩ : d.SplitSlot) = ⟨k,j.rev⟩ :=
      Q.order.symm.injective (congrArg Subtype.val h)
    have h' : i.rev = j.rev := by simpa using he
    simpa only [Fin.rev_rev] using congrArg Fin.rev h'
  rintro ⟨i,hi⟩
  obtain ⟨⟨l,j⟩,rfl⟩ := Q.order.symm.surjective i
  rw [splitHeight,Q.order.apply_symm_apply] at hi
  have he : l = k := Fin.ext (Nat.cast_injective (R := ℝ) hi)
  subst l
  exact ⟨j.rev,Subtype.ext (by change Q.order.symm ⟨k,j.rev.rev⟩ = _; rw [Fin.rev_rev])⟩

theorem order_axis (i : Fin (m)) :
    Q.order (Q.splitAxes k i).val = ⟨k,i.rev⟩ :=
  Q.order.apply_symm_apply _

theorem basis_respects : Fibre.Respects (blockHeight d) Q.splitHeight Q.splitBasis.val := by
  intro i j h
  exact Q.support i j (fun he ↦ h (congrArg (fun a : Fin d.length ↦ (a.val : ℝ)) he))

theorem inverse_respects :
    Fibre.Respects Q.splitHeight (blockHeight d) (Q.splitBasis⁻¹).val := by
  intro i j h
  have he : ((Q.splitBasis : M)⁻¹) = (Q.splitBasis⁻¹).val :=
    Matrix.inv_eq_left_inv Q.splitBasis.inv_mul
  rw [← he]
  exact Q.inverse_off_block i j (fun he ↦ h (congrArg (fun a : Fin d.length ↦ (a.val : ℝ)) he))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
