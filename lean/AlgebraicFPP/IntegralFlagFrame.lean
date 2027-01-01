import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalLineAxes
import AlgebraicFPP.IntegralFlagCentre

/-! The simultaneous frame on the split centre, including the signed small row. -/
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
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d


variable (M : LineAxes P hθ f) (hf : 0 < R.f)

variable {P hθ f} in
def LineAxes.blocks (M : LineAxes P hθ f) (hf : 0 < R.f) : BlockAxes P R (Idx) :=
  BlockAxes.ofLines M.F M.nz M.perpendicular M.norm hf

namespace LineAxes
local notation "B" => LineAxes.blocks M hf
def realEntry (k : R.Axis) : G :=
  ((J₀) (pairedBasis (R.c+R.d) R.c ((u₀) (R.realNumbering k),R.realNumbering k))).val

theorem blocks_line (i : Fin R.f) :
    (B).F.axis (R.slot (.inl i)) = realEntry P hθ f (R.realAxis i) :=
  (M.F.real_axis (R := R) i).trans (M.axes _)

theorem blocks_plane (i : Fin R.r) :
    (B).F.axis (R.slot (.inr i)) =
      realEntry P hθ f (R.plusAxis i) + realEntry P hθ f (R.minusAxis i) :=
  (M.F.paired_axis (R := R) i).trans (congrArg₂ (· + ·) (M.axes _) (M.axes _))

theorem blocks_grade (z : Fin R.blockNumber → ℝ) :
    (B).F.H z = ((J₀) (pairedElement (u₀) (fun i ↦ (z (R.blockAt i):ℂ)))).val :=
  M.grading (z ∘ R.blockAt)

#print axioms blocks_line
#print axioms blocks_plane
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
