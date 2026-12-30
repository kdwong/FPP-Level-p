import AlgebraicFPP.ReductiveInductionData

/-! Actions of a graded parabolic and its compact subgroup on the positive radical. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace ReductiveGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : g) (hA : (⨆ z : ℂ, (ad ℂ g H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)

local notation "q" => nonnegativeAdjointSubalgebra H
local notation "N" => adjointGradingRadical H

/-- The positive root space sum is an ideal of the nonnegative
subalgebra, as follows from the kernel of Levi projection. -/
def positiveSubmodule : LieSubmodule ℂ (q) g where
  __ := (N).toSubmodule
  lie_mem := by
    intro X y hy
    let Y : q := ⟨y,adjointGradingRadical_le_nonnegative H hA hreal hy⟩
    have hY := (adjointGradingLeviProjection_kernel H hA hreal Y).mpr hy
    apply (adjointGradingLeviProjection_kernel H hA hreal ⁅X,Y⁆).mp
    rw [LieHom.map_lie,hY,lie_zero]

def positiveAction : (q) →ₗ⁅ℂ⁆ Module.End ℂ (N) :=
  LieModule.toEnd ℂ (q) (positiveSubmodule H hA hreal)

theorem positiveAction_apply (X : q) (Y : N) :
    (positiveAction H hA hreal X Y : g) = ⁅(X : g),(Y : g)⁆ := rfl

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (O : GKCoordinates B g)
  (S : O.Presentation) (hH : O.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))

def positiveCoaction : TauCeti.Comodule ℂ B (N) :=
  letI := O.adjoint
  (subcomoduleOfAlgebraicPoints S.separates O.adjoint (N).toSubmodule
    (stable_radical O S H hH hA hreal)).instComodule

theorem positiveCoaction_adjoint :
    (TensorProduct.map (N).incl.toLinearMap LinearMap.id).comp
        (positiveCoaction H hA hreal O S hH).coact =
      O.adjoint.coact.comp (N).incl.toLinearMap := by
  letI := O.adjoint
  exact (subcomoduleOfAlgebraicPoints S.separates O.adjoint (N).toSubmodule
    (stable_radical O S H hH hA hreal)).subtype.map_coact

end ReductiveGrading

end ClassicalFPP
