import SharedGK.Modules.Basic
import AlgebraicFPP.RealNormalizerRestriction
import AlgebraicFPP.HermitianReflectionLift
import AlgebraicFPP.ReflectedConstituentForm
import AlgebraicFPP.RealReflectionPairSign
import AlgebraicFPP.RealRestrictedIsotypic
import AlgebraicFPP.RealReflectionSigns

/-! Indefiniteness or invariant extension across the two components. -/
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

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]

include K hH hc ht hJ hd hj hr hdr in
/-- Suppose that the restriction is irreducible and every constituent
of the specified compact type is lowest. Either the Hermitian form extends
to the full group or the two signs already occur among these lowest types. -/
theorem extension_form_or_indefinite (hin : Function.Injective j)
    (hdj : ∀ k, d (j k) = 1) (hi : r * r = 1)
    (hs : Function.Surjective t) (hb : Function.Bijective J) (hX : Simple X)
    (D : CompactWeightData Q) (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (π : Representation ℂ R.K V)
    (hπ : ∃ c : RationalRepresentation A₀ V, S.action c = π.comp j)
    (hl : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (S.action δ.action)
      (π.comp j), f.toLinearMap ≠ 0 → D.IsLowestJoint S X.obj.toJointRepresentation δ) :
    (∃ G : (inCoordinates R Z).InvariantHermitianForm γ, ∀ v w, G.toForm v w = H (J v) (J w)) ∨
      IndefiniteOn H (ABPTV.firstLevel S D X) := by
  obtain ⟨α,e,f,hα,he,heJ,hk,hf⟩ :=
    reflected_normalizer j d hdj hj r hi hdr Z.obj.compactAction X.obj.compactAction J hb π
  let F := connectedPairForm S K hQ X H hH
  let G := reflectedConstituent R γ S (Q.pairCoordinatesConjugation hQ) Z X j J F hin hb.2
    t ht hs hJ hc r hr α hα e heJ hk he
  have hsign : (∀ v w, H (e v) (e w) = H v w) ∨ (∀ v w, H (e v) (e w) = -H v w) :=
    sign_of_reflected_pair K hX hQ (coordinateForm S X H hH) hH.2.2 e he G (fun _ _ ↦ rfl)
  rcases hsign with heq|hneg
  · left
    refine exists_extension_form R γ S K hQ Z X j J H hH hc t ht hJ d hd hj r hr hdr ?_
    intro v w
    rw [← heJ,← heJ]
    exact heq (J v) (J w)
  right
  obtain ⟨δ,hδ,hm⟩ := first_level_of_normalized_restriction S D X ha (π.comp j) hπ hl
    α e.toLinearMap f hk hf
  obtain ⟨L,_,hL,v,hv,hp⟩ := joint_normalization S X H K hH δ hδ.1
  apply indefinite_of_normalized hL
  refine ⟨v,ABPTV.isotypic_le_firstLevel S X D hδ (Or.inl rfl) hv,e v,hm v hv,hp,?_⟩
  have hn : (L (e v) (e v)).re = -(L v v).re := by
    rcases hL with h|h <;> simp only [h,LinearMap.neg_apply,hneg,Complex.neg_re]
  exact hn.trans_lt (neg_lt_zero.mpr hp)

end SectionNine.TwoComponents
end ClassicalFPP
