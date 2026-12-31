import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalRectangle
import AlgebraicFPP.PrincipalDirection

/-! Equality of the deformations in tensor and split Cartan coordinates. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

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
    {c d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes c d


local notation "b₀" => pairedBasis (c+d) c
variable {P hθ f}
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (M : LineAxes P hθ f) (q : Grade c)

local notation "E₀" => M.F.dualAxes q M.nz M.perpendicular

theorem LineAxes.coordinates (i : Fin c) (l : Fin (c+d)) (k : Fin c) :
    (E₀).coordinates ((J₀) ((b₀) (l,k))).val i =
      if i = k ∧ (u₀) i = l then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [← M.axes]
    exact ((E₀).pairing i i).trans (if_pos rfl)
  · rename_i h
    have ne : ((u₀) i,i) ≠ (l,k) := fun e ↦ h ⟨congrArg Prod.snd e,congrArg Prod.fst e⟩
    change κ ((κ (M.F.axis i) (M.F.axis i))⁻¹ • M.F.axis i) _ = 0
    rw [map_smul,LinearMap.smul_apply,M.axes,rectangle_perp P hθ f _ _ _ _ ne,smul_zero]

theorem LineAxes.direction (I : Finset (Fin c)) :
    (SplitMatrices.parameter 1 (slope I)).comp (E₀).coordinates = pairedCovector (J₀) (u₀) I :=
  IsFlag.DualAxes.direction (J₀) (u₀) (E₀) (M.coordinates q) I

#print axioms LineAxes.direction
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
