import AlgebraicFPP.Symplectic.ConjugatePairAction
import SharedGK.Subquotients.Subobjects

/-! Conjugation of subquotients of Harish–Chandra modules. -/

noncomputable section
open WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

local notation "Pts" => WithConv (A →ₐ[ℂ] ℂ)

namespace Representations

variable (δ : PairConjugation P) (sep : AlgebraicPointsSeparate A)

/-- The canonical conjugate-linear identification over the given real structure. -/
def conjugateAntiIso (X : Representations.{0} P) :
    AntiIso δ.coordinate.equiv δ.lie X (X.conjugateModule δ sep) where
  e := ConjugateSpace.of X.V
  lie x v := by
    exact ((conjugateModule_action_apply δ sep X (δ.lie x) v).trans
      (congrArg (fun z ↦ ConjugateSpace.of X.V (X.action z v)) (δ.involutive x))).symm
  compact v := by
    unfold Representations.coact
    rw [conjugateModule_coaction]
    change TensorProduct.congr (ConjugateSpace.of X.V) δ.coordinate.equiv
      (X.coact ((ConjugateSpace.of X.V).symm (ConjugateSpace.of X.V v))) =
      TensorProduct.congr (ConjugateSpace.of X.V) δ.coordinate.equiv (X.coact v)
    rw [LinearEquiv.symm_apply_apply]

/-- Conjugation of algebraic modules in the original coordinates. -/
def conjugateTransport : AntiTransport.{0} P P δ.coordinate.equiv δ.lie where
  obj X := X.conjugateModule δ sep
  iso := conjugateAntiIso δ sep
  onto Y := δ.anti.transport.onto Y

/-- A quotient of a submodule becomes a quotient of a submodule after
conjugation, including when the ambient object is not admissible. -/
theorem AntiTransport.subquotient {a : A ≃ₛₗ[starRingEnd ℂ] A}
    {s : g ≃ₛₗ[starRingEnd ℂ] g} (T : AntiTransport.{0} P P a s)
    {X Y X' Y' : Representations.{0} P} (L : AntiIso a s X X') (M : AntiIso a s Y Y')
    (h : IsSubquotient X Y) : IsSubquotient X' Y' := by
  obtain ⟨N,i,q,mi,eq⟩ := h
  let E := T.iso N
  let i' := Antilinear.hom E.e M.e (linearMap i)
  let q' := Antilinear.hom E.e L.e (linearMap q)
  refine ⟨T.obj N,ofMap i' ((E.intertwines_iff M _).mpr (morphism_intertwines i)),
    ofMap q' ((E.intertwines_iff L _).mpr (morphism_intertwines q)),?_,?_⟩
  · exact (Antilinear.injective_iff E.e M.e _).mpr mi
  exact Antilinear.surjective E.e L.e eq

theorem IsSubquotient.conjugate {X Y : Representations.{0} P}
    (h : IsSubquotient X Y) :
    IsSubquotient (X.conjugateModule δ sep) (Y.conjugateModule δ sep) :=
  (conjugateTransport δ sep).subquotient (conjugateAntiIso δ sep X)
    (conjugateAntiIso δ sep Y) h

end Representations
end ClassicalFPP
