import AlgebraicFPP.Symplectic.RelativeBlockKernel

/-! Relative parabolics with one unitary factor and an unchanged second summand. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  {A₀ D₀ l l₀ h : Type}
  [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₀] [LieAlgebra ℂ l₀] [LieRing h] [LieAlgebra ℂ h]
  {T : GKCoordinates A₀ l} [T.Presentation] {T₀ : GKCoordinates D₀ l₀} [T₀.Presentation]

/-- The parabolic of the relative induction is a product with the
entire second Lie algebra. Only the kernel of the Levi projection is
prescribed, independently of any choice of coordinates on the Levi. -/
structure RelativeProduct (Q : C.BlockInductionCoordinates d B D)
    (N : RelativeNormalizedInductionData T T₀) (h : Type) [LieRing h] [LieAlgebra ℂ h] where
  lie : (g × h) ≃ₗ⁅ℂ⁆ l
  parabolic : (Q.parabolic × (⊤ : LieSubalgebra ℂ h)) ≃ₗ⁅ℂ⁆ N.parabolic
  inclusion : ∀ x y, (parabolic (x,y)).val = lie (x.val,y.val)
  kernel : ∀ x y, N.projection (parabolic (x,y)) = 0 ↔ Q.projection x = 0 ∧ y = 0

variable {N : RelativeNormalizedInductionData T T₀} {Q : C.BlockInductionCoordinates d B D}

namespace RelativeProduct
variable (r : Q.RelativeProduct N h)

/-- The first summand of the relative Levi. -/
def first : g →ₗ[ℂ] l := r.lie.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ g h)

theorem first_injective : Function.Injective r.first :=
  fun x y he ↦ congrArg Prod.fst
    (r.lie.injective (show r.lie (x,0) = r.lie (y,0) from he))

/-- The Levi map is the projection restricted to block diagonal
matrices and the second summand. -/
def levi (x : Q.levi) (y : (⊤ : LieSubalgebra ℂ h)) : l₀ :=
  N.projection (r.parabolic (LieSubalgebra.inclusion Q.levi_le x,y))

theorem projection (x : Q.parabolic) (y : (⊤ : LieSubalgebra ℂ h)) :
    N.projection (r.parabolic (x,y)) = r.levi (Q.projection x) y := by
  unfold levi
  rw [← sub_eq_zero,← map_sub,← map_sub]
  change N.projection (r.parabolic
    (x - LieSubalgebra.inclusion Q.levi_le (Q.projection x),y-y)) = 0
  rw [r.kernel,map_sub,Q.projection_levi,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

end RelativeProduct
end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
