import ClassicalFPP.SectionEightExteriorCompactBlocks
import ClassicalFPP.SectionEightExteriorSimplicity

/-! The two infinitesimal exterior-square actions of the compact Lie algebra. -/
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

theorem offDiagonal_action (Y : P.k) (A₀ : Mat)
    (hy : (C.phi Y.val).val = fromBlocks A₀ 0 0 (-A₀ᵀ)) (B F : Alt) :
    ⁅Y.val,C.offDiagonal (B,F)⁆ =
      C.offDiagonal (exteriorDerivative A₀ B,exteriorDerivative (-A₀ᵀ) F) := by
  apply C.phi.injective
  change C.phi ⁅Y.val,C.offDiagonal (B,F)⁆ =
    C.phi (C.offDiagonal (exteriorDerivative A₀ B,exteriorDerivative (-A₀ᵀ) F))
  rw [LieEquiv.map_lie]
  apply Subtype.ext
  change ⁅(C.phi Y.val).val,(C.phi (C.offDiagonal (B,F))).val⁆ = _
  rw [hy,C.offDiagonal_matrix,C.offDiagonal_matrix,Ring.lie_def]
  simp only [exteriorDerivative,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.mul_neg,Matrix.neg_mul,transpose_neg,transpose_transpose,zero_add,add_zero,
    sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,neg_neg,neg_add]

theorem scalar_offDiagonal (B F : Alt) :
    ⁅H₀,C.offDiagonal (B,F)⁆ = C.offDiagonal ((2:ℂ) • B,(-2:ℂ) • F) := by
  have h : (C.phi (H₀)).val = fromBlocks (1 : Mat) 0 0 (-(1 : Mat)ᵀ) := by
    rw [transpose_one,C.scalar_matrix]
  rw [C.offDiagonal_action _ _ h]
  apply congrArg C.offDiagonal
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [exteriorDerivative,two_smul,neg_smul]

end ClassicalFPP.SectionEight.StarCoordinates
