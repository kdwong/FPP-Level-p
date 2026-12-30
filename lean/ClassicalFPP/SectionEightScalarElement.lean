import ClassicalFPP.SectionEightEndTriple

/-! The scalar diagonal of the compact general linear algebra. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n

local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice

/-- The central element of the compact algebra with all entries one. -/
def scalarElement : D.h := C.coords.symm fun _ ↦ 1

theorem scalarElement_coord (i : Fin n) : C.coords C.scalarElement i = 1 := by
  rw [scalarElement,C.coords.apply_symm_apply]

theorem scalarElement_central (X : P.k) :
    ⁅((C.scalarElement : P.k) : 𝔤),X.val⁆ = 0 := by
  have hc := (matrixTheta_eq_self_iff _ _).mp (C.compact_fixed X)
  apply C.phi.injective
  change C.phi ⁅((C.scalarElement : P.k) : 𝔤),X.val⁆ = C.phi 0
  rw [LieEquiv.map_lie,map_zero]
  apply Subtype.ext
  change ⁅(C.phi ((C.scalarElement : P.k) : 𝔤)).val,(C.compact X).val⁆ = (0 : Matrix J J ℂ)
  rw [C.diag]
  ext i j
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.zero_apply]
  by_cases h : side i = side j
  · rcases i with i|i <;> rcases j with j|j <;>
      simp [side,diagonalEntries,C.scalarElement_coord] at h ⊢
  rw [hc i j h,mul_zero,zero_mul,sub_zero]

theorem paired_unit_weight (i j : J) (H : D.h) :
    ⁅((H : P.k) : 𝔤), C.phi.symm (R i j)⁆ =
      (diagonalEntries (C.coords H) i - diagonalEntries (C.coords H) j) • C.phi.symm (R i j) := by
  have hh : C.phi ((H : P.k) : 𝔤) = orthogonalPairingDiagonal (opposite (n := n))
      opposite_twice (diagonalEntries (C.coords H)) (entries_opposite _) := Subtype.ext (C.diag H)
  apply C.phi.injective
  change C.phi ⁅((H : P.k) : 𝔤), C.phi.symm (R i j)⁆ =
    C.phi ((diagonalEntries (C.coords H) i - diagonalEntries (C.coords H) j) • C.phi.symm (R i j))
  rw [LieEquiv.map_lie,hh,map_smul,C.phi.apply_symm_apply,lie_orthogonalPairingDiagonal_rootVector]

theorem plane_weights (i j : Fin n) (H : D.h) :
    ⁅((H : P.k) : 𝔤),C.positivePlane i j⁆ =
      (C.coords H i + C.coords H j) • C.positivePlane i j ∧
    ⁅((H : P.k) : 𝔤),C.negativePlane i j⁆ =
      -(C.coords H i + C.coords H j) • C.negativePlane i j := by
  constructor
  · rw [positivePlane,C.paired_unit_weight]
    change (C.coords H i - -C.coords H j) • _ = _
    rw [sub_neg_eq_add]
  rw [negativePlane,C.paired_unit_weight]
  change (-C.coords H j - C.coords H i) • _ = _
  rw [show -C.coords H j - C.coords H i = -(C.coords H i + C.coords H j) by abel]

theorem plane_signs (i j : Fin n) :
    ⁅((C.scalarElement : P.k) : 𝔤),C.positivePlane i j⁆ = (2:ℂ) • C.positivePlane i j ∧
    ⁅((C.scalarElement : P.k) : 𝔤),C.negativePlane i j⁆ = -((2:ℂ) • C.negativePlane i j) := by
  simpa only [C.scalarElement_coord,one_add_one_eq_two,neg_smul]
    using C.plane_weights i j C.scalarElement

end ClassicalFPP.SectionEight.StarCoordinates
