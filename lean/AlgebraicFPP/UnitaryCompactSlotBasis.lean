import AlgebraicFPP.UnitaryCompactSlots

/-! The diagonal action on the compact tangent quotient in unitary coordinates. -/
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
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

/-- The action of a diagonal tangent on the compact directions is
the difference of its two entries at each slot. -/
theorem compactGrade_entry (t : AlgebraicGroupLieAlgebra ℂ B) (b : (I) → ℂ)
    (ht : C.lie (Q.ambientPair.inclusion t) = diagonal b)
    (x : Q.stage.compactDirections) (u : d.CompactSlot) :
    Q.compactSlotEquiv (Q.stage.compactGrade t x) u =
      (b u.val.1 - b u.val.2) * Q.compactSlotEquiv x u := by
  obtain ⟨y,rfl⟩ := Q.stage.compactLeviImage.toSubmodule.mkQ_surjective x
  rw [Q.stage.compactGrade_mk,Q.compactSlotEquiv_mk,Q.compactSlotEquiv_mk]
  change C.lie ⁅(Q.stage.compactTangent t).val,y.val⁆ _ _ = _
  rw [Q.stage.compactTangent_val,LieEquiv.map_lie]
  change ⁅C.lie (Q.ambientPair.inclusion t),C.lie y.val⁆ _ _ = _
  rw [ht,Ring.lie_def,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

/-- The off-block matrix units form a simultaneous eigenbasis
for the full diagonal subalgebra. -/
def compactSlotBasis {J : Type} (e : J ≃ d.CompactSlot) :
    Module.Basis J ℂ Q.stage.compactDirections :=
  ((Pi.basisFun ℂ d.CompactSlot).map Q.compactSlotEquiv.symm).reindex e.symm

theorem compactSlotBasis_eigen {J : Type} (e : J ≃ d.CompactSlot)
    (t : AlgebraicGroupLieAlgebra ℂ B) (b : (I) → ℂ)
    (ht : C.lie (Q.ambientPair.inclusion t) = diagonal b) (j : J) :
    Q.stage.compactGrade t (Q.compactSlotBasis e j) =
      (b (e j).val.1 - b (e j).val.2) • Q.compactSlotBasis e j := by
  apply Q.compactSlotEquiv.injective
  have h : Q.compactSlotEquiv (Q.compactSlotBasis e j) =
      Pi.single (e j) (1:ℂ) := by
    simp [compactSlotBasis,Pi.basisFun_apply]
  funext u
  rw [Q.compactGrade_entry t b ht,map_smul,h,Pi.smul_apply]
  by_cases he : u = e j
  · subst u
    rw [smul_eq_mul]
  rw [Pi.single_eq_of_ne he,mul_zero,smul_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
