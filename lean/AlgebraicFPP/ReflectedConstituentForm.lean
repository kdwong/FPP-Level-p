import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianRestrictionMap

/-! Transport of the conjugate form to a stable constituent. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace SectionNine.TwoComponents

variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A l} (R : P.Presentation) (γ : PairConjugation P)
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {Q : GKCoordinates B g} (S : Q.Presentation) (δ : PairConjugation Q)
    (Z : HC.{0} R.pair) (X : HC.{0} S.pair) (j : S.K →* R.K)
    (J : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (H : (inCoordinates S X).InvariantHermitianForm δ)


variable (hj : Function.Injective j) (hJ : Function.Surjective J)
    (t : l →ₗ⁅ℂ⁆ g) (ht : ∀ x, δ.lie (t x) = t (γ.lie x))
    (hs : Function.Surjective t)
    (hL : ∀ x v, J (Z.obj.lieAction x v) = X.obj.lieAction (t x) (J v))
    (hc : ∀ a, R.conjugatedPoint γ (j a) = j (S.conjugatedPoint δ a))
    (r : R.K) (hr : R.conjugatedPoint γ r = r)
    (α : S.K → S.K) (hα : ∀ k, j (α k) = r * j k * r)
    (e : X.obj.V ≃ₗ[ℂ] X.obj.V)
    (he : ∀ v, e (J v) = J (Z.obj.compactAction r v))
    (hk : ∀ k v, e (X.obj.compactAction (α k) v) = X.obj.compactAction k (e v))

include hJ hL he in
private theorem conjugate_action (x : l) (v : X.obj.V) :
    e (X.obj.lieAction (t x) v) = X.obj.lieAction (t (R.pair.adjoint r x)) (e v) := by
  obtain ⟨u,rfl⟩ := hJ v
  rw [← hL,he,Z.obj.isGK.2.1,hL,he]

include hj hJ ht hs hL hc hr hα he hk in
/-- If the projection onto the constituent is surjective, the
reflected Hermitian form is invariant for the connected pair. -/
def reflectedConstituent (hi : Function.Involutive e) :
    (inCoordinates S X).InvariantHermitianForm δ := by
  refine ⟨(H.toForm.comp e.toLinearMap).compl₂ e.toLinearMap,
    ⟨fun v w ↦ H.hermitian.eq (e v) (e w)⟩,?_,?_⟩
  · intro x v w
    obtain ⟨y,rfl⟩ := hs x
    change H.toForm (e (X.obj.lieAction (t y) v)) (e w) =
      H.toForm (e v) (e (-X.obj.lieAction (δ.lie (t y)) w))
    have hh := conjugate_action R S Z X j J hJ t hL r e he
    have ha := R.conjugatedPoint_adjoint γ r y
    rw [hr] at ha
    rw [ht,hh,map_neg,hh,← ha,← ht]
    exact H.lieInvariant _ (e v) (e w)
  · apply (S.compact_hermitian_iff δ X _).mpr
    intro k v w
    have hcomm : S.conjugatedPoint δ (α k) = α (S.conjugatedPoint δ k) := by
      apply hj
      rw [← hc,hα,map_mul,map_mul,hr,hc,hα]
    have hf (b : S.K) (u : X.obj.V) :
        e (X.obj.compactAction b u) = X.obj.compactAction (α b) (e u) := by
      apply e.injective
      rw [hi,hk,hi]
    change H.toForm (e (X.obj.compactAction (S.conjugatedPoint δ k) v))
      (e (X.obj.compactAction k w)) = H.toForm (e v) (e w)
    rw [hf,hf,← hcomm]
    exact (S.compact_hermitian_iff δ X _).mp H.compactInvariant (α k) (e v) (e w)

end SectionNine.TwoComponents
end ClassicalFPP
