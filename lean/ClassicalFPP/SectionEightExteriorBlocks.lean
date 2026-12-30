import ClassicalFPP.SectionEightEndTriple
import ClassicalFPP.SectionEightAreaIndex

/-! Off-diagonal matrices for the two exterior squares. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "I" => Index r δ

private theorem skew_entry {ι : Type} (X : alternating ι) (i j : ι) :
    X.val j i = -X.val i j :=
  congrFun (congrFun (show X.valᵀ = -X.val from X.property) i) j

/-- The negative sign on the lower block makes $[E,F]$ have two
positive unit entries on the specified plane. -/
def offDiagonal : alternating (Fin n) × alternating (Fin n) →ₗ[ℂ] (𝔤) where
  toFun X := C.phi.symm ⟨fromBlocks 0 X.1.val (-X.2.val) 0,by
    apply (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mpr
    rintro (i|i) (j|j)
    · simp [opposite]
    · exact skew_entry X.1 i j
    · exact congrArg Neg.neg (skew_entry X.2 i j)
    · simp [opposite]⟩
  map_add' X Y := by
    rw [← map_add]
    apply congrArg C.phi.symm
    apply Subtype.ext
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [add_comm]
  map_smul' a X := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg C.phi.symm
    apply Subtype.ext
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp

theorem offDiagonal_matrix (B F : alternating (Fin n)) :
    (C.phi (C.offDiagonal (B,F))).val = fromBlocks 0 B.val (-F.val) 0 :=
  congrArg Subtype.val (C.phi.apply_symm_apply _)

theorem offDiagonal_injective : Function.Injective C.offDiagonal := by
  rintro ⟨B,F⟩ ⟨B',F'⟩ h
  have he := congrArg (fun z ↦ (C.phi z).val) h
  change (C.phi (C.offDiagonal (B,F))).val = (C.phi (C.offDiagonal (B',F'))).val at he
  rw [C.offDiagonal_matrix,C.offDiagonal_matrix] at he
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    exact congrFun (congrFun he (.inl i)) (.inr j)
  apply Subtype.ext
  ext i j
  exact neg_injective (congrFun (congrFun he (.inr i)) (.inl j))

theorem offDiagonal_positive (i j : Fin n) :
    C.offDiagonal (basic i j,0) = C.positivePlane i j := by
  apply C.phi.injective
  change C.phi (C.offDiagonal (basic i j,0)) = C.phi (C.positivePlane i j)
  apply Subtype.ext
  rw [C.offDiagonal_matrix,positivePlane,C.phi.apply_symm_apply]
  change fromBlocks 0 (basic i j).val (-(0 : Matrix (Fin n) (Fin n) ℂ)) 0 =
    (Matrix.single (.inl i) (.inr j) 1 : Matrix J J ℂ) - Matrix.single (.inl j) (.inr i) 1
  ext a b
  rcases a with a|a <;> rcases b with b|b <;> simp [basic,Matrix.single]

theorem offDiagonal_negative (i j : Fin n) :
    C.offDiagonal (0,basic i j) = C.negativePlane i j := by
  apply C.phi.injective
  change C.phi (C.offDiagonal (0,basic i j)) = C.phi (C.negativePlane i j)
  apply Subtype.ext
  rw [C.offDiagonal_matrix,negativePlane,C.phi.apply_symm_apply]
  change fromBlocks 0 (0 : Matrix (Fin n) (Fin n) ℂ) (-(basic i j).val) 0 =
    (Matrix.single (.inr j) (.inl i) 1 : Matrix J J ℂ) - Matrix.single (.inr i) (.inl j) 1
  ext a b
  rcases a with a|a <;> rcases b with b|b <;> simp [basic,Matrix.single]

end ClassicalFPP.SectionEight.StarCoordinates
