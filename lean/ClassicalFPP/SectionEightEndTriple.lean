import ClassicalFPP.SectionEightExterior
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2

/-! The rank-one subalgebra on the last quaternionic plane. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice

def positivePlane (i j : Fin n) : 𝔤 := C.phi.symm (R (.inl i) (.inr j))

def negativePlane (i j : Fin n) : 𝔤 := C.phi.symm (R (.inr j) (.inl i))

def planeCoroot (i j : Fin n) : D.h :=
  C.coords.symm (Pi.single i 1 + Pi.single j 1)

theorem planeCoroot_trace (i j : Fin n) :
    ∑ k, C.coords (C.planeCoroot i j) k = 2 := by
  simp [planeCoroot,Pi.single_apply,Finset.sum_add_distrib,one_add_one_eq_two]

theorem planeCoroot_matrix (i j : Fin n) :
    C.phi ((C.planeCoroot i j : P.k) : 𝔤) =
      R (.inl i) (.inl i) - R (.inr j) (.inr j) := by
  apply Subtype.ext
  change (C.phi ((C.planeCoroot i j : P.k) : 𝔤)).val =
    (R (.inl i) (.inl i)).val - (R (.inr j) (.inr j)).val
  rw [C.diag,planeCoroot,LinearEquiv.apply_symm_apply,
    orthogonalPairingRootVector_eq_diagonal,orthogonalPairingRootVector_eq_diagonal,
    Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext k
  rcases k with k|k <;> simp [diagonalEntries,opposite,Pi.single_apply] <;> abel

/-- On the two active coordinates, the top-right block of $E$ is $J$
and the bottom-left block of $F$ is $-J$. Their bracket has compact
diagonal entries $1,1$. -/
theorem plane_sl2 {i j : Fin n} (h : i ≠ j) :
    IsSl2Triple ((C.planeCoroot i j : P.k) : 𝔤) (C.positivePlane i j) (C.negativePlane i j) := by
  have ht := isSl2Triple_orthogonalPairing_long (opposite (n := n)) opposite_twice
    (.inl i) (.inr j) (by simp) (by simp [opposite]) (by simp [opposite]) (by simp [opposite,h])
  have he : C.phi (C.positivePlane i j) = R (.inl i) (.inr j) := C.phi.apply_symm_apply _
  have hf : C.phi (C.negativePlane i j) = R (.inr j) (.inl i) := C.phi.apply_symm_apply _
  constructor
  · intro hz
    exact ht.h_ne_zero ((C.planeCoroot_matrix i j).symm.trans (by rw [hz,map_zero]))
  · apply C.phi.injective
    change C.phi ⁅C.positivePlane i j,C.negativePlane i j⁆ = C.phi ((C.planeCoroot i j : P.k) : 𝔤)
    rw [LieEquiv.map_lie,he,hf,C.planeCoroot_matrix,ht.lie_e_f]
  · apply C.phi.injective
    change C.phi ⁅((C.planeCoroot i j : P.k) : 𝔤),C.positivePlane i j⁆ = C.phi (2 • C.positivePlane i j)
    rw [LieEquiv.map_lie,C.planeCoroot_matrix,he,ht.lie_h_e_nsmul,map_nsmul,he]
  · apply C.phi.injective
    change C.phi ⁅((C.planeCoroot i j : P.k) : 𝔤),C.negativePlane i j⁆ = C.phi (-(2 • C.negativePlane i j))
    rw [LieEquiv.map_lie,C.planeCoroot_matrix,hf,ht.lie_h_f_nsmul,map_neg,map_nsmul,hf]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem positivePlane_mem (i j : Fin n) : C.positivePlane i j ∈ P.p := by
  rw [C.noncompact,positivePlane,LieEquiv.apply_symm_apply]
  intro a b hab
  change (Matrix.single (.inl i) (.inr j) (1:ℂ) : Matrix J J ℂ) a b -
    (Matrix.single (.inl j) (.inr i) 1 : Matrix J J ℂ) a b = 0
  rcases a with a|a <;> rcases b with b|b <;> simp [side] at hab ⊢

theorem negativePlane_mem (i j : Fin n) : C.negativePlane i j ∈ P.p := by
  rw [C.noncompact,negativePlane,LieEquiv.apply_symm_apply]
  intro a b hab
  change (Matrix.single (.inr j) (.inl i) (1:ℂ) : Matrix J J ℂ) a b -
    (Matrix.single (.inr i) (.inl j) 1 : Matrix J J ℂ) a b = 0
  rcases a with a|a <;> rcases b with b|b <;> simp [side] at hab ⊢

end ClassicalFPP.SectionEight.StarCoordinates
