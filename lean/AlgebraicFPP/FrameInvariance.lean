import AlgebraicFPP.FrameLevi
import AlgebraicFPP.FrameReflection
import AlgebraicFPP.MatrixCoefficientPath

/-! Reflection invariance of a coefficient of the complexified Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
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

open EnvelopingPowers
variable {g W : Type} [LieRing g] [LieAlgebra ℂ g] [Module ℝ g] [IsScalarTower ℝ ℂ g]
    [AddCommGroup W] [Module ℂ W]
variable (h : A.IsLevi L) (φ : L →ₗ[ℝ] g)

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

/-- The automorphism acts on the real centralizer by the indicated
change of sign in one coordinate. -/
def Acts (φ : L →ₗ[ℝ] g) (i : I) (κ : g ≃ₗ⁅ℂ⁆ g) : Prop :=
  ∀ X Y : L, (Y : Matrix N N ℝ) = A.reflection i * (X : Matrix N N ℝ) * A.reflection i →
    κ (φ X) = φ Y

/-- A linear coefficient vanishing on the left and right ideals generated
by the compact rotations is fixed by reflection whenever the positive
zero space is larger than the negative zero space. -/
theorem invariant {K : Type} [Fintype K] (b : Module.Basis K ℂ g)
    (hb : ∀ k, b k ∈ LinearMap.range φ)
    (hφ : ∀ X Y, φ ⁅X,Y⁆ = ⁅φ X,φ Y⁆)
    (F : UniversalEnvelopingAlgebra ℂ g →ₗ[ℂ] W)
    (hr : ∀ Y hy, ∀ u, F (u * ι (φ (A.angle h Y hy))) = 0)
    (hl : ∀ Y hy, ∀ u, F (ι (φ (A.angle h Y hy)) * u) = 0)
    (hdim : Fintype.card J < Fintype.card I)
    (i : I) (κ : g ≃ₗ⁅ℂ⁆ g) (hk : A.Acts φ i κ) (u : UniversalEnvelopingAlgebra ℂ g) :
    F (Umap κ u) = F u := by
  let B := φ.comp (A.offDiagonal h)
  let S : Set g := {x | ∃ Z : L, (Z : Matrix N N ℝ) * (U) = 0 ∧
    ∃ M, x = φ Z + B M}
  let R : Set g := {x | ∃ Y hy, x = φ (A.angle h Y hy)}
  refine EnvelopingPowers.invariant ((LinearMap.range φ).restrictScalars ℤ) b hb S R ?_
    F ?_ ?_ κ ?_ ?_ u
  · rintro _ ⟨X,rfl⟩
    obtain ⟨Z,hz,M,Y,hy,rfl⟩ := A.decompose_levi h X
    refine ⟨φ Z + B M,⟨Z,hz,M,rfl⟩,φ (A.angle h Y hy),⟨Y,hy,rfl⟩,?_⟩
    rw [map_add,map_add]
    rfl
  · rintro _ ⟨Y,hy,rfl⟩
    exact hr Y hy
  · rintro _ ⟨Y,hy,rfl⟩
    exact hl Y hy
  · rintro _ ⟨Y,hy,rfl⟩
    have hy' : (axisFlip i * Y * axisFlip i)ᵀ = -(axisFlip i * Y * axisFlip i) := by
      simp only [transpose_mul,axisFlip_transpose,hy,Matrix.mul_neg,Matrix.neg_mul,
        Matrix.mul_assoc]
    exact ⟨_,hy',hk _ (A.angle h _ hy') (A.reflection_rotation i Y).symm⟩
  · rintro _ ⟨Z,hz,M,rfl⟩
    have hz' : κ (φ Z) = φ Z :=
      hk Z Z (A.reflection_fixed i Z ((h _).mp Z.property) hz).symm
    have he : κ (B M) = B (reflectMatrix (Pi.single i 1) M) :=
      hk (A.offDiagonal h M) (A.offDiagonal h _) (A.reflection_rectangular i M).symm
    rw [map_add,hz',he]
    refine bracket_path R B (φ Z) ?_ hdim (Pi.single i 1) M
    intro Y hy
    refine ⟨φ (A.angle h Y hy),⟨Y,hy,rfl⟩,fun X ↦ ?_⟩
    change ⁅φ (A.angle h Y hy),φ Z + φ (A.offDiagonal h X)⁆ =
        φ (A.offDiagonal h (Y * X))
    rw [← map_add,← hφ,A.angle_lie h Y hy Z hz]

end Frame
end ClassicalFPP.OrthogonalReflection
