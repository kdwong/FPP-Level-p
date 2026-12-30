import AlgebraicFPP.UnitaryLanglandsQuotient

/-! A principal-series quotient for a simple factor of a tensor product,
from the angular line and the labelled character of the full action. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

variable {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [W : M.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))]


theorem BlockLanglandsMaps.quotient_of_projections (h : C.BlockLanglandsMaps)
    (hd : d.IsValid) (u : ℝ) (e : l ≃ₗ⁅ℂ⁆ Q.levi) (X : Representations.{0} M)
    (hc : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1) (hi : X.IsIrreducible)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V)
    (J : X.V →ₗ[ℂ] V) (hJ : Function.Injective J)
    (hj : ∀ x w, J (X.action x w) = ρ (e x) (J w))
    (hp : ∀ v : V, v ≠ 0 → ∃ f : V →ₗ[ℂ] X.V, f v ≠ 0 ∧
      ∀ x w, f (ρ (e x) w) = X.action x (f w))
    (ha : Q.HasAngularLine u ρ) (hχ : Q.HasBlockCharacter u ρ) :
    Q.ShiftedPrincipalQuotient e (fun x ↦ -(u : ℂ) * (C.lie (e x).val).trace) X := by
  refine h.quotient Q hd u e X hc hi (Q.angular_line_of_projections ?_ ha)
    (Q.block_character_of_injection J hJ ?_ hχ)
  · intro v hv
    obtain ⟨f,hf,hx⟩ := hp v hv
    refine ⟨f,hf,fun x w ↦ ?_⟩
    have ht := hx (e.symm x) w
    rw [e.apply_symm_apply] at ht
    exact ht
  intro x v
  have ht := hj (e.symm x) v
  rw [e.apply_symm_apply] at ht
  exact ht

end UnitaryMatrixCoordinates

end ClassicalFPP
