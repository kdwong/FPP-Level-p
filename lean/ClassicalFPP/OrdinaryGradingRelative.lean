import ClassicalFPP.OrdinaryGradingEquivariance
import ClassicalFPP.RationalAdjointPairRestriction
import ClassicalFPP.RelativeProjectionData
import SharedGK.Modules.Subpairs

/-! The relative induction datum attached to a real grading of the adjoint algebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A


variable (H : ℂ ⊗[ℝ] g) (hB : AlgebraicPointsSeparate B)
  (hH : (compactPair P u).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
local notation "O" => compactPair P u
local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "Q" => parabolicPair P u H hB hH
local notation "M" => leviPair P u H hB hH

variable (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : ℂ ⊗[ℝ] g, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
local notation "pr" => adjointGradingLeviProjection H hA hreal
local notation "N" => adjointGradingRadical H

def parabolicPresentation (R : (O).Presentation) : (Q).Presentation :=
  R.subalgebra (Q) rfl (parabolic_adjoint P u H hB hH)

def leviPresentation (R : (O).Presentation) : (M).Presentation :=
  R.subalgebra (M) rfl (levi_adjoint P u H hB hH)


variable [P.pairCoordinates.Presentation] [R : (compactPair P u).Presentation]
  [S : (leviPair P u H hB hH).Presentation]

/-- The radical acts by the bracket on the kernel of the projection. -/
def relative : SectionFour.RelativeNormalizedInductionData P.pairCoordinates (M) := by
  letI := parabolicPresentation P u H hB hH R
  have hq := parabolic_adjoint P u H hB hH
  have hm := levi_adjoint P u H hB hH
  have ho := compact_bracket P u
  exact SectionFour.relativeDataOfProjection P.pairCoordinates (M) (O) (restriction P u)
    (q) (Q) rfl hq (pr) (projection_inclusion P u H hB hH hA hreal)
    (projection_adjoint P u H hB hH hA hreal) ho
    (EnvelopingCoaction.preservesBracket_of_injective _ _ ho (q).incl Subtype.val_injective hq)
    (adjointDifferential_of_injective (O) (Q) (q).incl Subtype.val_injective rfl hq
      (compact_differential P u))
    (EnvelopingCoaction.preservesBracket_of_injective _ _ ho (Z).incl Subtype.val_injective hm)
    (adjointDifferential_of_injective (O) (M) (Z).incl Subtype.val_injective rfl hm
      (compact_differential P u))

local notation "D" => relative P u H hB hH hA hreal

theorem radical_range : LinearMap.range (D).radicalEmbedding = (N).toSubmodule := by
  rw [(D).radical_range]
  ext X
  constructor
  · rintro ⟨V,hv,rfl⟩
    exact (adjointGradingLeviProjection_kernel H hA hreal V).mp hv
  intro hx
  let V : q := ⟨X,adjointGradingRadical_le_nonnegative H hA hreal hx⟩
  exact ⟨V,(adjointGradingLeviProjection_kernel H hA hreal V).mpr hx,rfl⟩

end ClassicalFPP.OrdinaryGrading
