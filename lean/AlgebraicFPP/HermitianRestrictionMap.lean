import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianPointAction

/-! Pullback under the projection to one constituent. -/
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

/-- Restriction of the pairing through the projection to a specified summand. -/
def projectionForm : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ :=
  (H.toForm.comp J.toLinearMap).compl₂ J.toLinearMap

theorem projectionForm_apply (v w : Z.obj.V) :
    projectionForm R S δ Z X j J H v w = H.toForm (J v) (J w) := rfl

theorem projectionForm_symm : (projectionForm R S δ Z X j J H).IsSymm :=
  ⟨fun v w ↦ H.hermitian.eq (J v) (J w)⟩

/-- The projection is equivariant for the connected component. -/
theorem projectionForm_compact
    (hc : ∀ a, R.conjugatedPoint γ (j a) = j (S.conjugatedPoint δ a))
    (d : R.K →* ℂ) (hj : ∀ k, d k = 1 → ∃ a, j a = k) :
    ∀ k, d k = 1 → ∀ v w, projectionForm R S δ Z X j J H
      (Z.obj.compactAction (R.conjugatedPoint γ k) v) (Z.obj.compactAction k w) =
      projectionForm R S δ Z X j J H v w := by
  intro k hk v w
  obtain ⟨a,rfl⟩ := hj k hk
  have he (b : S.K) (u : Z.obj.V) :
      J (Z.obj.compactAction (j b) u) = X.obj.compactAction b (J u) :=
    LinearMap.congr_fun (J.isIntertwining' b) u
  rw [projectionForm_apply,projectionForm_apply,hc,he,he]
  exact (S.compact_hermitian_iff δ X H.toForm).mp H.compactInvariant a (J v) (J w)

/-- The infinitesimal invariance relation holds before adding the
conjugate summand. The map on Lie algebras may kill the real center. -/
theorem projectionForm_lie (t : l →ₗ⁅ℂ⁆ g) (ht : ∀ x, δ.lie (t x) = t (γ.lie x))
    (hJ : ∀ x v, J (Z.obj.lieAction x v) = X.obj.lieAction (t x) (J v)) :
    ∀ x v w, projectionForm R S δ Z X j J H (Z.obj.lieAction x v) w =
      projectionForm R S δ Z X j J H v (-Z.obj.lieAction (γ.lie x) w) := by
  intro x v w
  rw [projectionForm_apply,projectionForm_apply,hJ,map_neg,hJ,← ht]
  exact H.lieInvariant (t x) (J v) (J w)

end SectionNine.TwoComponents
end ClassicalFPP
