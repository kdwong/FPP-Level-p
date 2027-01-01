import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPairedRows

/-! The two commuting families of real plane rotations. -/


noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {c n : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) n c)


theorem large_plane (i j : Fin n) (h : i ≠ j) :
    largeMatrix P f (signaturePlane P hθ f (.inl ⟨(i,j),h⟩)) = skewUnit i j ∧
    smallMatrix P f (signaturePlane P hθ f (.inl ⟨(i,j),h⟩)) = 0 := by
  unfold largeMatrix smallMatrix
  rw [signaturePlane_matrix]
  constructor <;> ext l k <;> simp [planeStart,planeEnd,skewUnit,Matrix.single_apply]

theorem small_plane (i j : Fin c) (h : i ≠ j) :
    smallMatrix P f (signaturePlane P hθ f (.inr ⟨(i,j),h⟩)) = skewUnit i j ∧
    largeMatrix P f (signaturePlane P hθ f (.inr ⟨(i,j),h⟩)) = 0 := by
  unfold largeMatrix smallMatrix
  rw [signaturePlane_matrix]
  constructor <;> ext l k <;> simp [planeStart,planeEnd,skewUnit,Matrix.single_apply]

include hθ in
theorem independent_planes (hr : P.AdjointDefinedOverReal) :
    PlanesOn (largeMatrix P f) (smallMatrix P f) ∧
    PlanesOn (smallMatrix P f) (largeMatrix P f) :=
  ⟨fun i j h ↦ ⟨_,signaturePlane_real P hθ f hr _,large_plane P hθ f i j h⟩,
   fun i j h ↦ ⟨_,signaturePlane_real P hθ f hr _,small_plane P hθ f i j h⟩⟩

#print axioms independent_planes
end RowRotation
end ClassicalFPP.OrdinaryGrading
