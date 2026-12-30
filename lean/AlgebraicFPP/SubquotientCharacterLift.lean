import AlgebraicFPP.AdmissibleCharacterLift

/-! Lifting a character of multiplicity one through an arbitrary subquotient. -/
noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

/-- Suppose that a character of the compact group occurs on a single line
in $X$ and occurs in a subquotient $J$. Then there is a submodule mapping
onto $J$ which contains the specified vector of that line and on which the
quotient map does not annihilate this vector. -/
theorem subquotient_character_lift
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    {X J : HC.{0} R.pair} (h : J.obj.IsSubquotient X.obj)
    (χ : R.K → ℂ) (x : X.obj.V)
    (hline : ∀ y, (∀ k, X.obj.compactAction k y = χ k • y) → ∃ a : ℂ, y = a • x)
    (hv : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = χ k • v) :
    ∃ (C : HC.{0} R.pair) (j : C ⟶ X) (q : C ⟶ J) (u : C.obj.V),
      Function.Injective (GK.linear j.hom) ∧ Function.Surjective (GK.linear q.hom) ∧
        GK.linear j.hom u = x ∧ GK.linear q.hom u ≠ 0 := by
  have hx := ((GK.isHC_iff X.obj).mp X.property).2.1
  obtain ⟨C,j,q,u,hj,hq,hu,hne⟩ := admissible_character_lift R ha hx h χ x hline hv
  exact ⟨C,ObjectProperty.homMk j,q,u,hj,hq,hu,hne⟩

end ClassicalFPP.ABPTV
