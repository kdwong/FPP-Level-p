import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianRestrictionMap
import AlgebraicFPP.HermitianReflectionAction
import AlgebraicFPP.JointNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm

/-! The invariant forms on the two extensions of a connected module. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra
namespace SectionNine.TwoComponents

variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A l} (R : P.Presentation) (γ : PairConjugation P)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {Q : CartanPair A₀ g₀}
    (S : Q.pairCoordinates.Presentation) (K : CompactRealization A₀)
    (hQ : Q.AdjointDefinedOverReal)
    (Z : HC.{0} R.pair) (X : HC.{0} S.pair) (j : S.K →* R.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := Q) S X H)
    (hc : ∀ a, R.conjugatedPoint γ (j a) = j (S.conjugatedPoint (Q.pairCoordinatesConjugation hQ) a))
    (t : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀))
    (ht : ∀ x, realLieConjugation g₀ (t x) = t (γ.lie x))
    (hJ : ∀ x v, J (Z.obj.lieAction x v) = X.obj.lieAction (t x) (J v))
    (d : R.K →* ℂ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (hj : ∀ k, d k = 1 → ∃ a, j a = k)
    (r : R.K) (hr : R.conjugatedPoint γ r = r) (hdr : d r = -1)

include K hH in
/-- The invariant pairing on the original connected module. -/
def connectedPairForm : (inCoordinates (P := Q.pairCoordinates) S X).InvariantHermitianForm
    (Q.pairCoordinatesConjugation hQ) := by
  letI := S
  have hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k) :=
    fun a b he ↦ K.separating a b fun k ↦ he (K.point k).ofConv
  exact (coordinateForm S X H hH).toPairForm X hQ hsep

include K hH hc ht hJ hd hj hr hdr in
/-- In the induced case the conjugate forms give the sum pairing. -/
theorem exists_induced_form (hi : r * r = 1) :
    ∃ G : (inCoordinates R Z).InvariantHermitianForm γ,
    ∀ v w, G.toForm v w = H (J v) (J w) +
      H (J (Z.obj.compactAction r v)) (J (Z.obj.compactAction r w)) := by
  let δ := Q.pairCoordinatesConjugation hQ
  let F := connectedPairForm S K hQ X H hH
  let B := projectionForm R S δ Z X j J F
  have hs := projectionForm_symm R S δ Z X j J F
  have hb := projectionForm_lie R γ S δ Z X j J F t ht hJ
  have hk := projectionForm_compact R γ S δ Z X j J F hc d hj
  exact ⟨inducedForm R γ Z r hr B hb d hd hdr hs hk hi, fun _ _ ↦ rfl⟩

include K hH hc ht hJ hd hj hr hdr in
/-- In the extension case invariance under a single reflection suffices. -/
theorem exists_extension_form
    (he : ∀ v w, H (J (Z.obj.compactAction r v)) (J (Z.obj.compactAction r w)) = H (J v) (J w)) :
    ∃ G : (inCoordinates R Z).InvariantHermitianForm γ,
      ∀ v w, G.toForm v w = H (J v) (J w) := by
  let δ := Q.pairCoordinatesConjugation hQ
  let F := connectedPairForm S K hQ X H hH
  let B := projectionForm R S δ Z X j J F
  have hs := projectionForm_symm R S δ Z X j J F
  have hb := projectionForm_lie R γ S δ Z X j J F t ht hJ
  have hk := projectionForm_compact R γ S δ Z X j J F hc d hj
  exact ⟨extensionForm R γ Z r hr B hb d hd hdr hs hk he, fun _ _ ↦ rfl⟩

end SectionNine.TwoComponents
end ClassicalFPP
