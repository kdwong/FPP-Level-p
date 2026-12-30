import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.SectionFourPairConjugationTransport

/-! Invariant forms under a change of coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

open WithConv

theorem pull_form (Γ : PairConjugation P) (γ : PairConjugation Q)
    (hκ : ∀ z, j (γ.lie z) = Γ.lie (j z))
    (hφ : ∀ x, a (Γ.coordinate.equiv x) = γ.coordinate.equiv (a x))
    (X : Representations.{0} P) (F : X.InvariantHermitianForm Γ) :
    ∃ G : (u.pull hB X).InvariantHermitianForm γ, ∀ x y, G.toForm x y = F.toForm x y := by
  refine ⟨{ toForm := F.toForm
            hermitian := F.hermitian
            lieInvariant := ?_
            compactInvariant := ?_ },fun _ _ ↦ rfl⟩
  · intro z v w
    change F.toForm (X.action (j z) v) w = F.toForm v (-X.action (j (γ.lie z)) w)
    rw [hκ]
    exact F.lieInvariant _ _ _
  · intro k v w
    change X.V at v w
    have ev := u.point hB X (γ.coordinate.point k).ofConv v
    have ew := u.point hB X k.ofConv w
    have he := F.compactInvariant (toConv (k.ofConv.comp a.toBialgHom.toAlgHom)) v w
    rw [coordinatePoint_pull_conjugation a.toBialgHom Γ.coordinate γ.coordinate hφ] at he
    exact (congrArg₂ (fun x y : X.V ↦ F.toForm x y) ev ew).trans he

end Identifies
end ClassicalFPP.SectionTen
