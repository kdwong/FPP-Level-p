import ClassicalFPP.SectionFourRelativeNormalizedInduction

/-! Frobenius reciprocity for actual normalized relative induction in
degree zero, retaining the original compact restriction and counits. -/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RelativeNormalizedInductionData

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

/-- The actual compact restriction followed by restriction to the
relative parabolic Lie algebra. -/
def parabolicRestrictionFunctor : Representations.{u} P ⥤ Representations.{u} N.parabolicPair :=
  Representations.restrictCompactFunctor N.compact ⋙
    Representations.restrictLieFunctor N.parabolic.incl
      N.parabolic_inclusion N.parabolic_adjoint

/-- Zeroth right-derived relative induction is ordinary Zuckerman
induction of the same normalized coinduced module. -/
def rightInductionZeroIso
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    N.rightInductionFunctor hP 0 ≅ N.normalizedCoinductionFunctor ⋙
      Representations.zuckermanFunctor hP N.compact.coordinate.toCoalgHom.toLinearMap := by
  letI := Representations.enoughInjectives N.ambient_bracket
  let Γ := Representations.zuckermanFunctor (Q := N.ambientPair)
    hP N.compact.coordinate.toCoalgHom.toLinearMap
  letI : Γ.IsRightAdjoint :=
    (Representations.restrictCompactZuckermanAdjunction N.compact hP).isRightAdjoint
  exact Functor.isoWhiskerLeft N.normalizedCoinductionFunctor Γ.rightDerivedZeroIsoSelf

/-- Maps into degree-zero normalized induction are precisely maps from
the actual parabolic restriction to the normalized inflated coefficient. -/
def rightInductionZeroHomEquiv
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : Representations.{u} P) (Z : Representations.{u} L) :
    (X ⟶ (N.rightInductionFunctor hP 0).obj Z) ≃+
      (N.parabolicRestrictionFunctor.obj X ⟶ N.normalizedInflationFunctor.obj Z) := by
  let e := (N.rightInductionZeroIso hP).app Z
  let e₀ : (X ⟶ (N.rightInductionFunctor hP 0).obj Z) ≃+
      (X ⟶ (N.normalizedCoinductionFunctor ⋙
        Representations.zuckermanFunctor hP N.compact.coordinate.toCoalgHom.toLinearMap).obj Z) :=
    { toFun f := f ≫ e.hom
      invFun f := f ≫ e.inv
      left_inv f := by simp
      right_inv f := by simp
      map_add' f g := by simp }
  let a := Representations.restrictCompactZuckermanAdjunction N.compact hP
  let b := RationalCoinduction.lieCoinductionAdjunction N.parabolic
    N.ambientPair N.parabolicPair N.ambient_bracket
    N.parabolic_adjoint N.parabolic_inclusion
  exact e₀.trans ((a.homAddEquiv X (N.normalizedCoinductionFunctor.obj Z)).symm.trans
    (b.homAddEquiv ((Representations.restrictCompactFunctor N.compact).obj X)
      (N.normalizedInflationFunctor.obj Z)).symm)

theorem rightInductionZeroHomEquiv_zero
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : Representations.{u} P) (Z : Representations.{u} L) :
    N.rightInductionZeroHomEquiv hP X Z 0 = 0 := by
  exact map_zero _

/-- A nonzero parabolic coefficient functional gives a nonzero map into
the actual degree-zero cohomologically induced module. -/
theorem exists_nonzero_rightInductionZero_map
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : Representations.{u} P) (Z : Representations.{u} L)
    (f : N.parabolicRestrictionFunctor.obj X ⟶ N.normalizedInflationFunctor.obj Z)
    (hf : f ≠ 0) : ∃ F : X ⟶ (N.rightInductionFunctor hP 0).obj Z, F ≠ 0 := by
  let e := N.rightInductionZeroHomEquiv hP X Z
  refine ⟨e.symm f, ?_⟩
  intro h
  apply hf
  have he := congrArg e h
  rw [e.apply_symm_apply, rightInductionZeroHomEquiv_zero] at he
  exact he

end ClassicalFPP.SectionFour.RelativeNormalizedInductionData
