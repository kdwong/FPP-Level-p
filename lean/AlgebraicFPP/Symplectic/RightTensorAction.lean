import ClassicalFPP.SectionFourLeviTensorFactors

/-! Restriction of the Lie action to the second tensor factor in a Hermitian Levi decomposition. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing


variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]

variable
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
    {Γ : PairConjugation P} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
    {φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
    {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {M : Representations.{0} P} 
    (S : HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j M)

/-- Interchanging the two tensor factors places the prescribed Lie algebra
action on the first factor. -/
theorem HermitianLeviTensorFactors.right_tensor
    {H : Type} [LieRing H] [LieAlgebra ℂ H]
    (f : H →ₗ⁅ℂ⁆ g₂) (d : H →ₗ⁅ℂ⁆ Module.End ℂ S.W.V)
    (hd : d = S.W.action.comp f) (σ : H → g) (hσ : ∀ x, σ x = j (0,f x)) :
    ∃ T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] M.V, Function.Bijective T ∧
      ∀ (x : H) (v : S.W.V) (w : S.Y.V),
        T (d x v ⊗ₜ[ℂ] w) = M.action (σ x) (T (v ⊗ₜ[ℂ] w)) := by
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule (U := M.V)
    (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
  let T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] M.V :=
    S.E.toLinearMap.comp (TensorProduct.comm ℂ S.W.V S.Y.V).toLinearMap
  refine ⟨T,S.E_bijective.comp (TensorProduct.comm ℂ S.W.V S.Y.V).bijective,?_⟩
  have ht (v : S.W.V) (w : S.Y.V) : T (v ⊗ₜ[ℂ] w) = S.E (w ⊗ₜ[ℂ] v) := by
    exact congrArg S.E (TensorProduct.comm_tmul (R := ℂ) (M := S.W.V) (N := S.Y.V) v w)
  intro x v w
  rw [ht,ht,hd,hσ,LieHom.comp_apply]
  have he := S.E_lie 0 (f x) w v
  simpa only [map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add] using he

end ClassicalFPP.SectionFour
