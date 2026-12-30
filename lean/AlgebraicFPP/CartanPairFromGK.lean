import AlgebraicFPP.AdjointReal
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.RealPointHermitianAlgebraic
import SharedGK.Modules.Structure
import ClassicalFPP.PairHermitianDual

/-! Recovering the real Cartan pair of a complex algebraic pair. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open ABPTV

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] (θ : g ≃ₗ⁅ℝ⁆ g)
  (Q : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)) [R : Q.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g

theorem complexified_fixed (X : 𝔤) :
    X ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ) ↔
      complexificationLieEquiv θ X = X := by
  have h : (fixedLieSubalgebra θ).toSubmodule = Module.End.eigenspace θ.toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff,one_smul]
    exact mem_fixedLieSubalgebra θ x
  change X ∈ (fixedLieSubalgebra θ).toSubmodule.baseChange ℂ ↔ _
  rw [h,← Module.End.eigenspace_baseChange_of_flat,Module.End.mem_eigenspace_iff]
  simp only [map_one,one_smul]
  rfl

/-- Realize the given algebraic pair with its original compact coordinate
algebra, provided its compact tangent image is the fixed subalgebra. -/
def cartanPair (hθ : IsCartanInvolution θ)
    (hr : ∀ X, X ∈ Q.inclusion.range ↔ complexificationLieEquiv θ X = X) :
    CartanPair A g where
  theta := θ
  isCartan := hθ
  inclusion := Q.inclusion
  injective_inclusion := R.injective
  range_eq_fixed := by
    ext X
    rw [hr,complexified_fixed]
  adjoint := Q.adjoint
  adjoint_bracket := R.adjoint_equations.2
  adjoint_differential := R.adjoint_differential

variable (K : CompactRealization A) {P : CartanPair A g}

include K in
/-- The compact real points detect descent of the restricted adjoint action. -/
theorem adjoint_real (Γ : PairConjugation P.pairCoordinates)
    (hc : Γ.coordinate = CoordinateConjugation.complexification A)
    (hl : Γ.lie = realLieConjugation g) : P.AdjointDefinedOverReal := by
  apply (K.adjoint_real_iff (P := P)).mpr
  intro k x
  have h := Γ.adjoint (K.complexPoints k) x
  have hfix : Γ.coordinate.point (K.complexPoints k) = K.complexPoints k := by
    rw [hc]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  rw [hfix,hl] at h
  exact h.symm

end ClassicalFPP.CompactFactor
