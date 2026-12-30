import ClassicalFPP.SectionEightExteriorDirections
import ClassicalFPP.SectionEightScalarElement

/-! The compact Lie algebra in the isotropic coordinates for the two exterior powers. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => alternating (Fin n)
local notation "H₀" => ((C.scalarElement : P.k) : 𝔤)

theorem compact_matrix_exists (A₀ : Mat) :
    ∃ Y : P.k, (C.phi Y.val).val = fromBlocks A₀ 0 0 (-A₀ᵀ) := by
  let M : Matrix J J ℂ := fromBlocks A₀ 0 0 (-A₀ᵀ)
  have hm : M ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n))) := by
    apply (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mpr
    rintro (i|i) (j|j) <;> simp [M,opposite]
  let X := C.phi.symm ⟨M,hm⟩
  have hx : (C.phi X).val = M := congrArg Subtype.val (C.phi.apply_symm_apply _)
  refine ⟨⟨X,?_⟩,hx⟩
  rw [cartan_compact_iff_complexTheta_fixed]
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi ((complexificationLieEquiv P.theta) X)).val = (C.phi X).val
  rw [C.theta,hx,matrixTheta_eq_self_iff]
  rintro (i|i) (j|j) <;> simp [M,side]

theorem compact_matrix_form (Y : P.k) :
    ∃ A₀ : Mat, (C.phi Y.val).val = fromBlocks A₀ 0 0 (-A₀ᵀ) := by
  have h := (matrixTheta_eq_self_iff _ _).mp (C.compact_fixed Y)
  refine ⟨(C.phi Y.val).val.toBlocks₁₁,?_⟩
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · exact h _ _ (by simp [side])
  · exact h _ _ (by simp [side])
  exact (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp
    (C.phi Y.val).property (.inl j) (.inl i)

theorem scalar_matrix :
    (C.phi (H₀)).val = fromBlocks (1 : Mat) 0 0 (-1) := by
  rw [C.diag]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [diagonalEntries,diagonal_apply,Matrix.one_apply,C.scalarElement_coord] <;> split <;> simp

end ClassicalFPP.SectionEight.StarCoordinates
