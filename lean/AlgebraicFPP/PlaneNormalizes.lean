import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpecialGroup
import AlgebraicFPP.PairEquations
import AlgebraicFPP.ConnectedImageRestriction
import ClassicalFPP.RationalPointHomBialgebra
import ClassicalFPP.FiniteCoefficientAdjoint

/-! Normalization of a connected subgroup is detected on its Lie algebra. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule TauCeti.Comodule TauCeti.GeneralLinear
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (π : A →ₐc[ℂ] B) (hs : Function.Surjective π) (hb : AlgebraicPointsSeparate B)
    (hc : ∀ x : B, x*x=x → x=0 ∨ x=1)

include hs hb hc in
theorem normalizes (p : G A)
    (hn : ∀ D, ∃ E, coordinateTangentMap π E = conjugateTangent p (coordinateTangentMap π D))
    (q : G B) : ∃ q' : G B, pointPullback π q' = p * pointPullback π q * p⁻¹ := by
  let u := ((MulAut.conj p).toMonoidHom).comp (pointPullback (F := ℂ) π)
  let f := π.toAlgHom.comp (pointConjugation p)
  have hu (k : G B) : (u k).ofConv = k.ofConv.comp f :=
    congrArg WithConv.ofConv (point_comp_pointConjugation p (pointPullback π k)).symm
  let s := bialgHomOfPointHom hb f u hu
  have he (D) : coordinateTangentMap s D = conjugateTangent p (coordinateTangentMap π D) := by
    apply tangentFunctional_injective
    ext a
    rw [conjugate_functional,coordinateTangentMap_functional,coordinateTangentMap_functional]
    rfl
  obtain ⟨r,hr⟩ := CompactFactor.factor_of_tangent_image π hs s hb hc
    (fun D ↦ by rw [he];exact hn D)
  refine ⟨pointPullback r q,WithConv.ext ?_⟩
  apply AlgHom.ext
  intro a
  change q.ofConv (r (π a)) = (u q).ofConv a
  rw [hu]
  exact congrArg q.ofConv (show r (π a) = f a from DFunLike.congr_fun hr a)

variable {I : Type} [Fintype I] [DecidableEq I] (c : TauCeti.Comodule ℂ A (I → ℂ))

theorem deriv_conj (p : G A) (D) :
    deriv c (conjugateTangent p D) * array c p = array c p * deriv c D := by
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←mulVec_mulVec,←mulVec_mulVec,deriv_apply,deriv_apply,
    array_apply,array_apply]
  exact lieAction_conjugateTangent_apply c p D x

#print axioms normalizes
end ClassicalFPP.OrdinaryGrading.PlaneRotation
