import SharedGK.Modules.Basic
import AlgebraicFPP.RealReflectionForm
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.JointNormalization

/-! The sign of a compact involution on a Hermitian form after restriction. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra CategoryTheory
namespace SectionNine
open private ClassicalFPP.SectionNine.involution_scalar_sign from AlgebraicFPP.RealReflectionForm
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {R : P.pairCoordinates.Presentation} {X : HC.{0} R.pair}

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- If an involution carries an invariant form to another invariant
form, its multiplier is one of the two signs. -/
theorem sign_of_reflected_pair (K : CompactRealization A₀) (hX : Simple X)
    (hP : P.AdjointDefinedOverReal)
    (H : InvariantHermitianForm (P := P) R X) (hH : H.Nondegenerate)
    (e : X.obj.V ≃ₗ[ℂ] X.obj.V) (he : Function.Involutive e)
    (G : (inCoordinates (P := P.pairCoordinates) R X).InvariantHermitianForm (P.pairCoordinatesConjugation hP))
    (hG : ∀ v w, G.toForm v w = H.toForm (e v) (e w)) :
    (∀ v w, H.toForm (e v) (e w) = H.toForm v w) ∨
      (∀ v w, H.toForm (e v) (e w) = -H.toForm v w) := by
  letI := R
  let F := ABPTV.InvariantHermitianForm.ofPairForm X hP G
  have hf : F.Nondegenerate := by
    constructor
    · intro v hv
      apply e.injective
      rw [map_zero]
      apply hH.1
      intro w
      obtain ⟨u,rfl⟩ := e.surjective w
      exact (hG v u).symm.trans (hv u)
    · intro v hv
      apply e.injective
      rw [map_zero]
      apply hH.2
      intro w
      obtain ⟨u,rfl⟩ := e.surjective w
      exact (hG u v).symm.trans (hv u)
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨a,_,ha⟩ := H.scalar_of_simple K.complexPoints K.separating
    (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl) F K.regular hX hH hf
  apply ClassicalFPP.SectionNine.involution_scalar_sign H.toForm e he (r := (a : ℂ))
  intro v w
  exact (hG v w).symm.trans (LinearMap.congr_fun (LinearMap.congr_fun ha v) w)

end SectionNine
end ClassicalFPP
