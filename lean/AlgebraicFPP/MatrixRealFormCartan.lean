import SharedGK.Modules.Basic
import AlgebraicFPP.AdjointClosedMatrices
import AlgebraicFPP.SphericalStabilizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

local notation "gc" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
variable [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- A faithful complex matrix realization in which the real form is
closed under adjoints supplies an adapted Cartan involution, with
its action on the entire complexification. -/
theorem matrix_real_form_cartan
    (ρ : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective ρ)
    (hstar : ∀ x, ∃ y, ρ y = -(ρ x)ᴴ)
    (hreal : ∀ x y, ρ y = -(ρ x)ᴴ → ρ (σ y) = -(ρ (σ x))ᴴ) :
    ∃ θ : g ≃ₗ⁅ℝ⁆ g, IsCartanInvolution θ ∧
      ∀ X, ρ (complexificationLieEquiv θ X) = -(ρ (σ X))ᴴ := by
  let r : g →ₗ⁅ℝ⁆ Matrix I I ℂ :=
    { toLinearMap := (ρ.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ g 1)
      map_lie' := by
        intro x y
        change ρ ((1 : ℂ) ⊗ₜ[ℝ] ⁅x,y⁆) = ⁅ρ ((1 : ℂ) ⊗ₜ[ℝ] x),ρ ((1 : ℂ) ⊗ₜ[ℝ] y)⁆
        rw [← ρ.map_lie,LieAlgebra.ExtendScalars.bracket_tmul,mul_one] }
  have hr : Function.Injective r := by
    intro x y h
    have he : (1 : ℂ) ⊗ₜ[ℝ] x = (1 : ℂ) ⊗ₜ[ℝ] y := hi h
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.reLm) he
  have hs (x : g) : ∃ y, r y = -(r x)ᴴ := by
    obtain ⟨Y,hY⟩ := hstar ((1 : ℂ) ⊗ₜ[ℝ] x)
    have hc := hreal _ _ hY
    rw [complexificationConjugation_tmul, map_one] at hc
    obtain ⟨y,hy⟩ := exists_real_lie_element Y (hi (hc.trans hY.symm))
    exact ⟨y,(congrArg ρ hy).trans hY⟩
  obtain ⟨θ,hθ,he⟩ := cartan_of_adjoint_closed r hr hs
  refine ⟨θ,hθ,?_⟩
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => rw [map_add,map_add,map_add,map_add,hX,hY,conjTranspose_add,neg_add]
  | tmul z x =>
    rw [complexificationLieEquiv_tmul,complexificationConjugation_tmul]
    have hm (a : ℂ) (y : g) : ρ (a ⊗ₜ[ℝ] y) = a • r y := by
      change ρ (a ⊗ₜ[ℝ] y) = a • ρ ((1 : ℂ) ⊗ₜ[ℝ] y)
      rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hm,hm,he,conjTranspose_smul,starRingEnd_apply,star_star,smul_neg]

end Complexification
end ClassicalFPP.ABPTV
