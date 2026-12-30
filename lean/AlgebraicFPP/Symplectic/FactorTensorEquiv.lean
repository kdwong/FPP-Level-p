import ClassicalFPP.SectionFourLeviTensorFactors
import ClassicalFPP.CanonicalProductPairTensor

/-! The actual Levi tensor map as an intertwining linear equivalence. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour.HermitianLeviTensorFactors
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
  {φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {Z : Representations.{0} P}
local notation "hK" => (inferInstance : (productPairCoordinates P₁ P₂).Presentation).separates

variable (T : HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j Z)

def intertwiner : (T.Y.V ⊗[ℂ] T.W.V) ≃ₗ[ℂ] Z.V := by
  letI := productRationalTensor T.Y.coaction T.W.coaction
  letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A)
    (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ Z.coaction
  exact LinearEquiv.ofBijective T.E.toLinearMap T.E_bijective

theorem intertwiner_tmul (x : g₁) (y : g₂) (v : T.Y.V) (w : T.W.V) :
    T.intertwiner (T.Y.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] T.W.action y w) =
      Z.action (j (x,y)) (T.intertwiner (v ⊗ₜ[ℂ] w)) :=
  T.E_lie x y v w

theorem intertwiner_action (z : g₁ × g₂) (v : Z.V) :
    T.intertwiner.symm (Z.action (j z) v) =
      (productPairTensor P₁ P₂ (hK) T.Y T.W).action z (T.intertwiner.symm v) := by
  obtain ⟨w,rfl⟩ := T.intertwiner.surjective v
  rw [LinearEquiv.symm_apply_apply]
  apply T.intertwiner.injective
  rw [LinearEquiv.apply_symm_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [productPairTensor_action_tmul]
    exact (T.intertwiner_tmul z.1 z.2 x y).symm

end ClassicalFPP.SectionFour.HermitianLeviTensorFactors
