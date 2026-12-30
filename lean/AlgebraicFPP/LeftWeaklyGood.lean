import AlgebraicFPP.LeftRealization
import AlgebraicFPP.MiddleTransformation
import SharedGK.Comparison.AmbientMiddle

/-! Equivalence of the two middle-degree realizations on the closed weakly good range. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha)) [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "R" => ambientPresentation P ha
local notation "T" => restrictedPresentation Q hb

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

/-- A single transformation identifies the left and right middle-degree
inductions on every algebraic module of weakly good infinitesimal character. -/
theorem exists_induction_comparison :
    ∃ α : leftInduction Q ha hb Q.degree ⟶ rightInduction Q ha hb Q.degree,
      ∀ (Z : GK.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
        (letI := T
         Q.HasLeviInfinitesimalCharacter Z ξ) →
        (∀ β, 0 ≤ Q.shiftedPairing ξ β) → IsIso (α.app Z) :=
  exists_induction_comparison_of_ambient Q ha hb (R).separates (T).separates
    (hasAmbientComparison Q ha hb (R).separates (T).separates)

/-- For any inducing Harish-Chandra module in the weakly good range,
the normalized left and right derived functors agree in degree S. -/
theorem weaklyGood_induction_iso_of_character (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h)
    (hχ : letI := T
          Q.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hgood : ∀ β, 0 ≤ Q.shiftedPairing ξ β) :
    Nonempty ((leftInduction Q ha hb Q.degree).obj Z.obj ≅
      (rightInduction Q ha hb Q.degree).obj Z.obj) := by
  obtain ⟨α, hα⟩ := exists_induction_comparison ha Q hb
  let := hα Z.obj ξ hχ hgood
  exact ⟨asIso (α.app Z.obj)⟩

/-- For the very same simple inducing module in the weakly good range,
the normalized left and right derived functors agree in degree S. -/
theorem weaklyGood_induction_iso (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h)
    (_hs : Simple Z)
    (hχ : letI := T
          Q.HasLeviInfinitesimalCharacter Z.obj ξ)
    (hgood : ∀ β, 0 ≤ Q.shiftedPairing ξ β) :
    Nonempty ((leftInduction Q ha hb Q.degree).obj Z.obj ≅
      (rightInduction Q ha hb Q.degree).obj Z.obj) := by
  exact weaklyGood_induction_iso_of_character ha Q hb Z ξ hχ hgood

/-- The left and right descriptions at the fixed proper parabolic
are equivalent. Both retain the original character and the original
non-strict inequalities. -/
theorem leftWeaklyGoodAt_iff : LeftWeaklyGoodAt ha X Q hb ↔ WeaklyGoodAt ha X Q hb := by
  constructor
  · rintro ⟨Z, ξ, hs, hχ, hgood, ⟨e⟩⟩
    obtain ⟨j⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ hgood
    exact ⟨Z, ξ, hs, hχ, hgood, ⟨e ≪≫ j⟩⟩
  · rintro ⟨Z, ξ, hs, hχ, hgood, ⟨e⟩⟩
    obtain ⟨j⟩ := weaklyGood_induction_iso ha Q hb Z ξ hs hχ hgood
    exact ⟨Z, ξ, hs, hχ, hgood, ⟨e ≪≫ j.symm⟩⟩

/-- Existence of a proper weakly good realization is independent of the
choice of the two normalized middle-degree derived functors. -/
theorem hasProperLeftWeaklyGood_iff :
    HasProperLeftWeaklyGood ha X ↔ HasProperWeaklyGood ha X := by
  constructor
  · rintro ⟨B, hB, hH, q, hq, h⟩
    exact ⟨B, hB, hH, q, hq, (leftWeaklyGoodAt_iff ha X q hq).mp h⟩
  · rintro ⟨B, hB, hH, q, hq, h⟩
    exact ⟨B, hB, hH, q, hq, (leftWeaklyGoodAt_iff ha X q hq).mpr h⟩

end ClassicalFPP.ABPTV
