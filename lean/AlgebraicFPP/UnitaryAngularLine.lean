import AlgebraicFPP.UnitaryAngularWeight
import AlgebraicFPP.UnitaryBlockFibre

/-! The compact line in the inducing representation of a unitary Levi. -/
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
  (Q : C.BlockInductionCoordinates d B D)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The restriction to the compact subalgebra of the inducing Levi
contains the prescribed one-dimensional character. -/
def HasAngularLine (u : ℝ) (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ (x : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ)
    (b : Matrix (Fin q) (Fin q) ℂ), C.lie x.val = unitaryBlockDiagonal a b →
      ρ x v = d.angularTrace u (C.lie x.val) • v

theorem angular_line_of_projections {u : ℝ}
    {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {ρ' : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hp : ∀ v : V, v ≠ 0 → ∃ f : V →ₗ[ℂ] W, f v ≠ 0 ∧
      ∀ x w, f (ρ x w) = ρ' x (f w))
    (h : Q.HasAngularLine u ρ) : Q.HasAngularLine u ρ' := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨f,hf,hx⟩ := hp v hv
  refine ⟨f v,hf,fun x a b h ↦ ?_⟩
  rw [← hx,he x a b h,map_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
