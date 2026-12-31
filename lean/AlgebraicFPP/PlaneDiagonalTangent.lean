import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactDiagonalData
import ClassicalFPP.TangentHopfQuotient

/-! The joint determinant equation leaves the Lie algebra of the compact blocks unchanged. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.ParityTensor
open RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

local notation "pt" f:arg => pointPullback (F := ℂ) f



variable {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}
    {p : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ)}
    (R : CompactDiagonal A B ψ p)


theorem CompactDiagonal.tangent (hs : AlgebraicPointsSeparate A)
    (t : A) (ht : ∀ h : G A, h.ofConv t = signValue (ψ h)) :
    Function.Surjective (coordinateTangentMap R.w) := by
  intro D
  have h₁ : Coalgebra.counit (R := ℂ) t = 1 :=
    (ht 1).trans ((congrArg signValue (map_one ψ)).trans signValue_one)
  have h : LinearMap.ker R.w.toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional A D) := by
    intro x hx
    change R.w x = 0 at hx
    have hε : Coalgebra.counit (R := ℂ) x = 0 :=
      (CoalgHomClass.counit_comp_apply R.w x).symm.trans (by rw [hx,map_zero])
    have h₀ : (t+1)*x = 0 := by
      apply hs
      intro q
      rw [map_mul,map_add,ht (toConv q),map_one,map_zero]
      rcases Int.units_eq_one_or (ψ (toConv q)) with e|e
      · obtain ⟨z,hz⟩ := (R.ker _).mpr e
        exact mul_eq_zero_of_right _ ((AlgHom.congr_fun hz x).symm.trans
          ((congrArg z hx).trans (map_zero z)))
      rw [e,signValue_neg,neg_add_cancel,zero_mul]
    have he := congrArg (tangentFunctional A D) h₀
    rw [tangentFunctional_mul,hε,mul_zero,zero_add,map_add,h₁,← Bialgebra.counitAlgHom_apply,map_one,map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  obtain ⟨E,hE⟩ := exists_tangentFunctional_descend R.w R.surj D h
  exact ⟨E,tangentFunctional_injective ((coordinateTangentMap_functional R.w E).trans hE)⟩

#print axioms CompactDiagonal.tangent
end ClassicalFPP.SectionSeven.ParityTensor
