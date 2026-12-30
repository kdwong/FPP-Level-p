import AlgebraicFPP.CoverDescendingPair
import AlgebraicFPP.TangentCover

/-! A criterion for the descent of an irreducible Harish-Chandra module. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour CompactFactor TauCeti.Comodule

namespace SectionSeven.PairCover
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (F : PairCover Γ γ)
  (Y : Representations.{0} Q)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)

include hc R S in
/-- A simple Harish-Chandra module descends if one nonzero vector
has all its coefficients in the image of the coordinate ring. -/
theorem of_descending_vector (hi : Y.IsIrreducible) (hh : Y.IsHarishChandra)
    (v : Y.V) (hv : v ≠ 0)
    (hd : Y.coact v ∈ LinearMap.range (F.coordinates.toCoalgHom.toLinearMap.lTensor Y.V)) :
    ∃ X : Representations.{0} P, X.IsIrreducible ∧ X.IsHarishChandra ∧
      ∃ e : X.V ≃ₗ[ℂ] Y.V, ∀ x w, e (X.action (F.lie x) w) = Y.action x (e w) := by
  obtain ⟨d,he⟩ := F.algebraic.descend_coaction_of_vector Y hc hi v hv hd
  have ha : ∀ z : A, z*z = z → z = 0 ∨ z = 1 := by
    intro z hz
    rcases hc (F.coordinates z) (by rw [← map_mul,hz]) with h | h
    · exact Or.inl (F.injective (h.trans (map_zero F.coordinates).symm))
    exact Or.inr (F.injective (h.trans (map_one F.coordinates).symm))
  have hs := (F.tangent_bijective R.separates ha hc S.injective).2
  let ρ := Y.action.comp F.lie.symm.toLieHom
  let X := Representations.ofCoefficients (P := P) Y.V ρ d (F.algebraic.descended_compatible Y hs d he)
  have hX : X.coaction = d := Representations.coaction_ofCoefficients _ _ _ _
  have hsimple : X.IsIrreducible := by
    unfold Representations.IsIrreducible
    rw [hX]
    exact F.algebraic.descended_simple Y d he hi
  refine ⟨X,hsimple,(X.isHC_iff_of_simple hsimple).mpr ?_,LinearEquiv.refl ℂ Y.V,?_⟩
  · rw [hX]
    exact F.algebraic.descended_admissible Y d he hh
  intro x w
  change Y.action (F.lie.symm (F.lie x)) w = Y.action x w
  rw [F.lie.symm_apply_apply]

end SectionSeven.PairCover

end ClassicalFPP
