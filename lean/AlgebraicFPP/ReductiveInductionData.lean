import AlgebraicFPP.ReductiveGradingProjection
import ClassicalFPP.RelativeProjectionData
import SharedGK.Modules.Subpairs

/-! Ordinary induction from the zero part of a real adjoint grading
of a possibly nonsemisimple reductive Lie algebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.ReductiveGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
    (O : GKCoordinates B l) (S : O.Presentation)
    (H : l) (hH : O.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))

local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "Q" => parabolicPair O S H hH
local notation "M" => leviPair O S H hH
variable (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ l H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : l, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
local notation "pr" => adjointGradingLeviProjection H hA hreal
local notation "N" => adjointGradingRadical H
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {P : GKCoordinates A l} [P.Presentation] (r : GKCoordinates.CompactRestriction P O)

def parabolicPresentation : (Q).Presentation :=
  S.subalgebra (Q) rfl (parabolic_adjoint O S H hH)

def leviPresentation : (M).Presentation :=
  S.subalgebra (M) rfl (levi_adjoint O S H hH)

variable [T₀ : (leviPair O S H hH).Presentation]

/-- The parabolic action on the nilradical is the bracket and the
compact group acts via the given restriction. -/
def relative : SectionFour.RelativeNormalizedInductionData P (M) := by
  letI : O.Presentation := S
  letI R := parabolicPresentation O S H hH
  exact SectionFour.relativeDataOfProjection P (M) O r
    (q) (Q) rfl (parabolic_adjoint O S H hH) (pr)
    (projection_inclusion O S H hH hA hreal)
    (projection_adjoint O S H hH hA hreal) S.preservesBracket
    R.preservesBracket (fun D x ↦ R.adjoint_differential D x)
    T₀.preservesBracket (fun D x ↦ T₀.adjoint_differential D x)

local notation "D" => relative O S H hH hA hreal r

theorem radical_range : LinearMap.range (D).radicalEmbedding = (N).toSubmodule := by
  rw [(D).radical_range]
  ext X
  constructor
  · rintro ⟨V,hv,rfl⟩
    exact (adjointGradingLeviProjection_kernel H hA hreal V).mp hv
  intro hx
  let V : q := ⟨X,adjointGradingRadical_le_nonnegative H hA hreal hx⟩
  exact ⟨V,(adjointGradingLeviProjection_kernel H hA hreal V).mpr hx,rfl⟩

end ClassicalFPP.ReductiveGrading
