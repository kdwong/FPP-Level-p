import AlgebraicFPP.AdmissibleSubquotient
import AlgebraicFPP.FixedLineQuotient
import AlgebraicFPP.CharacterLift

/-! Lifting a character of multiplicity one through a subquotient of an admissible module. -/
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
in $X$ and occurs in a subquotient $J$. If $X$ is admissible then there is a Harish-Chandra submodule mapping
onto $J$ which contains the specified vector of that line and on which the
quotient map does not annihilate this vector. -/
theorem admissible_character_lift
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    {X : GK.{0} R.pair} {J : HC.{0} R.pair}
    (hX : R.pair.group.FiniteMultiplicities X.compactAction) (h : J.obj.IsSubquotient X)
    (χ : R.K → ℂ) (x : X.V)
    (hline : ∀ y, (∀ k, X.compactAction k y = χ k • y) → ∃ a : ℂ, y = a • x)
    (hv : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = χ k • v) :
    ∃ (C : HC.{0} R.pair) (j : C.obj ⟶ X) (q : C ⟶ J) (u : C.obj.V),
      Function.Injective (GK.linear j) ∧ Function.Surjective (GK.linear q.hom) ∧
        GK.linear j u = x ∧ GK.linear q.hom u ≠ 0 := by
  obtain ⟨C,j,q,hj,hq⟩ := harishChandra_subquotient hX h
  letI := compact_semisimple R ha C
  obtain ⟨v,hv,hχ⟩ := hv
  obtain ⟨w,hw,hwχ⟩ := lift_character q hq χ v hχ
  obtain ⟨a,he⟩ := hline (GK.linear j w) (fun k ↦ by
    rw [← GK.group,hwχ,map_smul])
  have ha' : a ≠ 0 := by
    intro hzero
    have hw' : w = 0 := hj (by rw [he,hzero,zero_smul,map_zero])
    exact hv (by rw [← hw,hw',map_zero])
  refine ⟨C,j,q,a⁻¹ • w,hj,hq,?_,?_⟩
  · rw [map_smul,he,inv_smul_smul₀ ha']
  · rw [map_smul,hw]
    exact smul_ne_zero (inv_ne_zero ha') hv

end ClassicalFPP.ABPTV
