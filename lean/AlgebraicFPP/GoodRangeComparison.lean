import AlgebraicFPP.InductionInStages
import ClassicalFPP.SectionThreeGoodRangeRealization

/-! The good-range theorem used for the two descriptions of normalized
cohomological induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

/-- The irreducibility statement of Section 3 is equivalent to simplicity of
the ABPTV derived induction in the good range. The inducing object and its
Levi infinitesimal character are fixed throughout the comparison. -/
theorem goodRangeInduction_iff [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    SectionThree.GoodRangeInductionIrreducibilityStatement Q ↔
      ∀ (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
        Simple Z → Q.HasLeviInfinitesimalCharacter Z.obj ξ →
        (∀ β, 0 < Q.shiftedPairing ξ β) → Simple (induced Q ha hb Q.degree Z.obj) := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  have hs (Y : Representations.{0} Q.leviPair) :
      Y.IsIrreducible ↔ Simple Y := Y.simple_iff.trans (GK.simple_iff Y).symm
  have ht (Y : Representations.{0} Q.leviPair) :
      (Q.rightCohomologicalInduction Q.degree Y).IsIrreducible ↔
        Simple (induced Q ha hb Q.degree Y) :=
    (Representations.simple_iff (Q.rightCohomologicalInduction Q.degree Y)).trans
      ((GK.simple_iff _).symm.trans (Simple.iff_of_iso (rightInductionIso Q ha hb Q.degree Y)))
  constructor
  · intro h Z ξ hi hχ hp
    exact (ht Z.obj).mp (h Z.obj ξ (Z.obj.isHC_iff.mp Z.property)
      ((hs Z.obj).mpr ((HC.simple_iff Z).mp hi)) hχ hp)
  · intro h Y ξ hy hi hχ hp
    let Z : HC.{0} (levi Q hb) := ⟨Y,Y.isHC_iff.mpr hy⟩
    exact (ht Y).mpr (h Z ξ ((HC.simple_iff Z).mpr ((hs Y).mp hi)) hχ hp)

/-- The single good-range hypothesis of Section 3 suffices for the
irreducibility step in the subsequent applications. -/
theorem goodRangeSimple_of_sectionThree
    (h : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := ambientPresentation P ha
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q) :
    GoodRangeSimple (P := P) ha := by
  intro B _ _ Q hb Z ξ hs hχ hp
  exact Or.inr ((goodRangeInduction_iff ha Q hb).mp (h Q hb) Z ξ hs hχ hp)

end ClassicalFPP.ABPTV
