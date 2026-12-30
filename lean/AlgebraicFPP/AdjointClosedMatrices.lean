import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixRealification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution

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

/-- On a real Lie algebra with nondegenerate Killing form, a faithful
complex matrix representation closed under adjoints determines a
Cartan involution. The realification of the representation identifies
the negative adjoint with the negative transpose. -/
theorem cartan_of_adjoint_closed [IsKilling ℝ g]
    (ρ : g →ₗ⁅ℝ⁆ Matrix I I ℂ) (hρ : Function.Injective ρ)
    (hc : ∀ x : g, ∃ y : g, ρ y = -(ρ x)ᴴ) :
    ∃ θ : g ≃ₗ⁅ℝ⁆ g, IsCartanInvolution θ ∧ ∀ x, ρ (θ x) = -(ρ x)ᴴ := by
  choose f hf using hc
  have hinv : Function.Involutive f := by
    intro x
    apply hρ
    rw [hf,hf,conjTranspose_neg,conjTranspose_conjTranspose,neg_neg]
  let d : g →ₗ⁅ℝ⁆ g :=
    { toFun := f
      map_add' := fun x y ↦ hρ (by
        rw [hf,map_add,conjTranspose_add,neg_add,map_add,hf,hf])
      map_smul' := fun t x ↦ hρ (by
        simp only [hf,map_smul,RingHom.id_apply,conjTranspose_smul,star_trivial,smul_neg])
      map_lie' := fun {x y} ↦ hρ (by
        rw [hf,ρ.map_lie,ρ.map_lie,hf,hf,Ring.lie_def,Ring.lie_def,
          conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,neg_sub,neg_mul_neg,neg_mul_neg]) }
  let θ := LieEquiv.ofBijective d hinv.bijective
  let r := (complexMatrixRealification (ι := I)).toLieHom.comp ρ
  have hr : Function.Injective r := complexMatrixRealification_injective.comp hρ
  have ha (x : g) : r (θ x) = -(r x)ᵀ := by
    change complexMatrixRealification (ρ (f x)) = -(complexMatrixRealification (ρ x))ᵀ
    rw [hf,map_neg]
    exact congrArg Neg.neg (complexMatrixRealification_star (ρ x))
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ r hr ha
  letI : HasCentralRadical ℝ g := hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact ⟨θ,isCartanInvolution_of_posDef_derived θ hinv hp,hf⟩

end Complexification
end ClassicalFPP.ABPTV
