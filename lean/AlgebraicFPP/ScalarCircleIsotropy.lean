import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleAction
import AlgebraicFPP.HCFirstLevel

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
namespace ABPTV.ScalarCircle
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g J l C : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [Group C] [LieRing l] [LieAlgebra ℝ l]
  {Q : HarishChandraPair J (ℂ ⊗[ℝ] l)} (j : C →* J)
  (q : R.K × ℂˣ →* J) (p : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
  (d : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ ℂ)

/-- The kernel of the adjoint action acts trivially on the negative
eigenspace of the Cartan involution. Hence its compact representation
extends across the scalar quotient with scalar degree zero. -/
theorem isotropy_extension (D : CompactWeightData P) (hq : Function.Surjective q)
    (z : R.K) (ζ : ℂ) (had : ∀ x, R.pair.adjoint z x = x)
    (hker : ∀ (k : R.K) (t : ℂˣ), q (k,t) = 1 →
      ∃ i : ℕ, k = z ^ i ∧ (t : ℂ) * ζ ^ i = 1) :
    ∃ γ : Representation ℂ J D.noncompact,
      ∀ k t, γ (q (k,t)) = isotropyRepresentation R D k := by
  let _ := P.adjoint
  have hz : isotropyRepresentation R D z = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (R.action D.noncompact.instComodule z x).val = x.val
    rw [R.action_apply]
    have h := atPoint_natural (R.point z) D.noncompact.subtype.toLinearMap
      D.noncompact.subtype.map_coact x
    exact h.symm.trans ((LinearMap.congr_fun (R.adjoint z) x.val).trans (had _))
  have hc (i : ℕ) (v : D.noncompact) :
      isotropyRepresentation R D (z ^ i) v = (ζ ^ i) ^ (0 : ℕ) • v := by
    rw [map_pow,hz,one_pow,pow_zero,one_smul]
    rfl
  obtain ⟨γ,hγ⟩ := extend q hq z ζ hker (isotropyRepresentation R D) 0 hc
  exact ⟨γ,fun k t ↦ by rw [hγ,pow_zero,one_smul]⟩

end ABPTV.ScalarCircle
end ClassicalFPP
