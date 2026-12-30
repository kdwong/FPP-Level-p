import ClassicalFPP.SectionFourRelativeNormalizedInduction
import AlgebraicFPP.Symplectic.CoordinatePull
import SharedGK.CharacterTwists.Characters

/-! Both restrictions of normalized inflation, in arbitrary Levi
and parabolic coordinates over the same compact group. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing


namespace RelativeNormalizedInductionData

variable {A B C g l h r : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [LieRing h] [LieAlgebra ℂ h] [LieRing r] [LieAlgebra ℂ r]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

theorem normalized_point (V : Representations.{0} L) (q : B →ₐ[ℂ] ℂ) (v : V.V) :
    atPoint q (N.normalizedInflationFunctor.obj V).coaction v =
      q (N.determinant.value : B) • atPoint q V.coaction v := by
  let X := Representations.inflate N.projection N.projection_inclusion N.projection_adjoint V
  have he := pairCharacterTwist_atPoint N.determinant X q v
  have he' : atPoint q X.coaction v = atPoint q V.coaction v :=
    congrArg (fun d : TauCeti.Comodule ℂ B V.V ↦ atPoint q d v)
      (Representations.inflate_coaction N.projection N.projection_inclusion N.projection_adjoint V)
  exact he.trans (congrArg (fun w : V.V ↦ q (N.determinant.value : B) • w) he')

variable {U : GKCoordinates C h} [U.Presentation] {W : GKCoordinates C r} [W.Presentation]
  {a : B ≃ₐc[ℂ] C} {i : h ≃ₗ⁅ℂ⁆ l} {j : r ≃ₗ⁅ℂ⁆ N.parabolic}
  (u : Identifies L U a i) (w : Identifies N.parabolicPair W a j)
  (hc : AlgebraicPointsSeparate C) (V : Representations.{0} L)

theorem pulled_normalized_point (q : C →ₐ[ℂ] ℂ) (c : ℂ)
    (he : (q.comp a.toBialgHom.toAlgHom) (N.determinant.value : B) = c) (v : V.V) :
    atPoint q (w.pull hc (N.normalizedInflationFunctor.obj V)).coaction v =
      c • atPoint q (u.pull hc V).coaction v := by
  rw [w.point,u.point,N.normalized_point,he]

theorem pulled_normalized_action (x : r) (y : h) (c : ℂ)
    (hy : N.projection (j x) = i y)
    (he : LinearMap.trace ℂ N.radical.V (N.radical.action (j x)) = c) (v : V.V) :
    (w.pull hc (N.normalizedInflationFunctor.obj V)).action x v =
      (show V.V from (u.pull hc V).action y v) + c • v := by
  let X := Representations.inflate N.projection N.projection_inclusion N.projection_adjoint V
  change (show V.V from (pairCharacterTwist N.determinant X).action (j x) v) =
    V.action (i y) v + c • v
  rw [pairCharacterTwist_action]
  change V.action (N.projection (j x)) v +
    (pairDeterminantCharacter N.radical 1).differential (j x) • v = _
  rw [hy,pairDeterminantCharacter_one_apply,he]

end RelativeNormalizedInductionData
end ClassicalFPP.SectionFour
