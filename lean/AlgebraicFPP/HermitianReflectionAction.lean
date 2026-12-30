import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianPointAction
import AlgebraicFPP.HermitianTwoComponents

/-! Extension and induction of a Hermitian form across a reflection. -/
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
variable (Z : HC.{0} R.pair)
    (r : R.K) (hr : R.conjugatedPoint γ r = r)
    (B : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ)
    (hb : ∀ x v w, B (Z.obj.lieAction x v) w = B v (-Z.obj.lieAction (γ.lie x) w))

include hr hb in
/-- The reflection preserves the infinitesimal invariance relation
because its adjoint action commutes with the real structure. -/
theorem reflectedSum_lie (x : l) (v w : Z.obj.V) :
    reflectedSum Z.obj.compactAction r B (Z.obj.lieAction x v) w =
      reflectedSum Z.obj.compactAction r B v (-Z.obj.lieAction (γ.lie x) w) := by
  have he : γ.lie (R.pair.adjoint r x) = R.pair.adjoint r (γ.lie x) :=
    (R.conjugatedPoint_adjoint γ r x).trans (by rw [hr])
  rw [reflectedSum_apply,reflectedSum_apply,hb,map_neg (Z.obj.compactAction r),Z.obj.isGK.2.1,Z.obj.isGK.2.1,hb,he]

variable (d : R.K →* ℂ) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (hdr : d r = -1) (hs : B.IsSymm)
    (hk : ∀ k, d k = 1 → ∀ v w, B (Z.obj.compactAction (R.conjugatedPoint γ k) v)
      (Z.obj.compactAction k w) = B v w)

include hr hb hd hdr hs hk in
/-- In the induced case the sum of the two conjugate forms is invariant.
No choice of a Hermitian form on the induced module is required. -/
def inducedForm (hi : r * r = 1) : (inCoordinates R Z).InvariantHermitianForm γ :=
  ⟨reflectedSum Z.obj.compactAction r B, reflectedSum_symm Z.obj.compactAction r B hs,
    reflectedSum_lie R γ Z r hr B hb,
    (R.compact_hermitian_iff γ Z _).mpr
      (reflectedSum_compact Z.obj.compactAction (R.conjugatedPoint γ) d hd r hi hdr hr B hk)⟩

include hr hb hd hdr hs hk in
/-- If the chosen reflection is isometric, the form itself extends. -/
def extensionForm
    (he : ∀ v w, B (Z.obj.compactAction r v) (Z.obj.compactAction r w) = B v w) :
    (inCoordinates R Z).InvariantHermitianForm γ :=
  ⟨B,hs,hb,(R.compact_hermitian_iff γ Z _).mpr
      (compact_of_reflection Z.obj.compactAction (R.conjugatedPoint γ) d hd r hdr hr B hk he)⟩

end SectionNine.TwoComponents
end ClassicalFPP
