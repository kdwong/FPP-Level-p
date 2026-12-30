import AlgebraicFPP.OrthogonalFrameBlocks

/-! The rotations and the rectangular summand as elements of the real Levi. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.OrthogonalReflection

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

namespace Frame

variable (A : Frame N I J)

local notation "U" => A.large
local notation "V" => A.small
local notation "D" => A.form
local notation "T" => A.grading

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : LieSubalgebra ℝ (Matrix N N ℝ)}

/-- The real Levi consists of the infinitesimal isometries commuting
with the compact grading. -/
def IsLevi (L : LieSubalgebra ℝ (Matrix N N ℝ)) : Prop :=
  ∀ X, X ∈ L ↔ A.Lies X

variable (h : A.IsLevi L)

/-- A rotation of the larger definite summand regarded as a Levi element. -/
def angle (h : A.IsLevi L) (Y : Matrix I I ℝ) (hy : Yᵀ = -Y) : L :=
  ⟨A.rotation Y,(h _).mpr (A.rotation_lies Y hy)⟩

/-- The linear inclusion of the rectangular summand. -/
def offDiagonal (h : A.IsLevi L) : Matrix I J ℝ →ₗ[ℝ] L where
  toFun M := ⟨A.rectangular M,(h _).mpr (A.rectangular_lies M)⟩
  map_add' M N' := by
    apply Subtype.ext
    change A.rectangular (M + N') = A.rectangular M + A.rectangular N'
    simp only [rectangular,transpose_add,Matrix.mul_add,Matrix.add_mul]
    exact add_add_add_comm _ _ _ _
  map_smul' r M := by
    apply Subtype.ext
    change A.rectangular (r • M) = r • A.rectangular M
    simp only [rectangular,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_add]

theorem angle_lie (Y : Matrix I I ℝ) (hy : Yᵀ = -Y)
    (Z : L) (hz : (Z : Matrix N N ℝ) * (U) = 0) (M : Matrix I J ℝ) :
    ⁅A.angle h Y hy,Z + A.offDiagonal h M⁆ = A.offDiagonal h (Y * M) := by
  rw [lie_add]
  have hf : ⁅A.angle h Y hy,Z⁆ = 0 := by
    apply Subtype.ext
    exact A.bracket_fixed Z ((h _).mp Z.property) hz Y
  rw [hf,zero_add]
  apply Subtype.ext
  exact A.bracket_rectangular Y hy M

theorem decompose_levi (X : L) :
    ∃ Z : L, (Z : Matrix N N ℝ) * (U) = 0 ∧ ∃ M Y, ∃ hy : Yᵀ = -Y,
      X = Z + A.offDiagonal h M + A.angle h Y hy := by
  obtain ⟨Z,hz,hu,M,Y,hy,he⟩ := A.decompose X ((h _).mp X.property)
  exact ⟨⟨Z,(h _).mpr hz⟩,hu,M,Y,hy,Subtype.ext he⟩

end Frame
end ClassicalFPP.OrthogonalReflection
