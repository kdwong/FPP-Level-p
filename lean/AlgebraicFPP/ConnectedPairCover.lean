import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.SectionSevenPairCover
import SharedGK.Modules.Structure

/-! A covering of connected pairs from a differential and an injective
map of coordinate algebras compatible with both real structures. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open SectionFour SectionSeven RationalComodule

variable {B C g h : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h]
  (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates C h) [T : Q.Presentation]

theorem connected_pair_cover
    (r : B →ₐc[ℂ] C) (hi : Function.Injective r)
    (hp : AlgebraicPointsSeparate C) (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (j : h ≃ₗ⁅ℂ⁆ g)
    (Γ : PairConjugation P) (δ : CoordinateConjugation C) (κ : h ≃ₛₗ[starRingEnd ℂ] h)
    (hκ : ∀ z, j (κ z) = Γ.lie (j z))
    (hδ : ∀ x, r (Γ.coordinate.equiv x) = δ.equiv (r x))
    (he : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap r D)) :
    ∃ (γ : PairConjugation Q) (F : PairCover Γ γ),
      γ.coordinate = δ ∧ γ.lie = κ ∧ F.lie = j := by
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap T.injective
  have ha := pairCoordinate_adjoint_of_connected P Q r j.toLieHom hp hc
    R.adjoint_differential T.adjoint_differential he
  let γ := pairCoordinateConjugation P Q r j.toLieHom j.injective Γ δ κ hκ hδ he ha
  exact ⟨γ,⟨r,hi,hp,j,he,ha,hκ,hδ⟩,rfl,rfl,rfl⟩

end ClassicalFPP.CompactFactor
