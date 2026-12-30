import AlgebraicFPP.LeftWeaklyGood
import AlgebraicFPP.GoodRangeComparison

/-! The left form of the good-range theorem and its consequences for right induction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

open CategoryTheory.Limits

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the weakly good range, the assertion that the induced module is zero
or simple is equivalent for the two functors, even on the walls. -/
theorem weaklyGood_dichotomy_iff [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)
    (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h)
    (hs : Simple Z)
    (hχ : letI := restrictedPresentation Q hb
          Q.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hw : ∀ β, 0 ≤ Q.shiftedPairing ξ β) :
    (IsZero ((leftInduction Q ha hb Q.degree).obj Z.obj) ∨
      Simple ((leftInduction Q ha hb Q.degree).obj Z.obj)) ↔
    (IsZero ((rightInduction Q ha hb Q.degree).obj Z.obj) ∨
      Simple ((rightInduction Q ha hb Q.degree).obj Z.obj)) := by
  obtain ⟨e⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ hw
  exact or_congr ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩ (Simple.iff_of_iso e)

/-- A simple subquotient rules out vanishing in the weakly good range.
The assertion for left induction then identifies that constituent with
the whole induced module for both functors. The inducing module is fixed. -/
theorem weaklyGood_iso_of_subquotient [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)
    (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h)
    (hs : Simple Z)
    (hχ : letI := restrictedPresentation Q hb
          Q.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hw : ∀ β, 0 ≤ Q.shiftedPairing ξ β)
    (hd : IsZero ((leftInduction Q ha hb Q.degree).obj Z.obj) ∨
      Simple ((leftInduction Q ha hb Q.degree).obj Z.obj))
    (X : HC.{0} (ambient P ha)) (hX : Simple X)
    (hsub : X.obj.IsSubquotient ((leftInduction Q ha hb Q.degree).obj Z.obj) ∨
      X.obj.IsSubquotient ((rightInduction Q ha hb Q.degree).obj Z.obj)) :
    Nonempty (X.obj ≅ (leftInduction Q ha hb Q.degree).obj Z.obj) ∧
    Nonempty (X.obj ≅ (rightInduction Q ha hb Q.degree).obj Z.obj) := by
  haveI : Simple X.obj := (HC.simple_iff X).mp hX
  obtain ⟨e⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ hw
  rcases hsub with h | h
  · haveI := hd.resolve_left (simple_subquotient_nonzero h)
    obtain ⟨j⟩ := h.nonempty_iso
    exact ⟨⟨j⟩, ⟨j ≪≫ e⟩⟩
  · have hd' := (weaklyGood_dichotomy_iff ha Q hb Z ξ hs hχ hw).mp hd
    haveI := hd'.resolve_left (simple_subquotient_nonzero h)
    obtain ⟨j⟩ := h.nonempty_iso
    exact ⟨⟨j ≪≫ e.symm⟩, ⟨j⟩⟩

/-- The irreducibility assertion of [KV95, Theorem 0.50] in the strict
good range, for normalized left induction in degree S. -/
def LeftGoodRangeIrreducibility : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B] (Q : ProperThetaStableParabolic P B)
    (hb : IsLinearlyReductive.{0} B) (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
    letI := restrictedPresentation Q hb
    Simple Z → Q.HasLeviInfinitesimalCharacter Z.obj ξ →
    (∀ β, 0 < Q.shiftedPairing ξ β) →
    Simple ((leftInduction Q ha hb Q.degree).obj Z.obj)

/-- The left form of irreducibility is equivalent to the irreducibility
statement used in Section 3. -/
theorem leftGoodRangeIrreducibility_iff :
    LeftGoodRangeIrreducibility (P := P) ha ↔
    ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := ambientPresentation P ha
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q := by
  constructor
  · intro h B _ _ Q hb
    apply (goodRangeInduction_iff ha Q hb).mpr
    intro Z ξ hs hχ hp
    obtain ⟨e⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ (fun β ↦ (hp β).le)
    exact (Simple.iff_of_iso e).mp (h Q hb Z ξ hs hχ hp)
  · intro h B _ _ Q hb Z ξ hs hχ hp
    obtain ⟨e⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ (fun β ↦ (hp β).le)
    exact (Simple.iff_of_iso e).mpr
      ((goodRangeInduction_iff ha Q hb).mp (h Q hb) Z ξ hs hχ hp)

/-- In particular the left form of [KV95, Theorem 0.50] suffices for
the assertion about right induction used in induction in stages. -/
theorem goodRangeSimple_of_left (h : LeftGoodRangeIrreducibility (P := P) ha) :
    GoodRangeSimple (P := P) ha :=
  goodRangeSimple_of_sectionThree ha ((leftGoodRangeIrreducibility_iff ha).mp h)

end ClassicalFPP.ABPTV
