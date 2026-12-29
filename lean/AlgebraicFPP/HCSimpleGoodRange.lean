import SharedGK.LowestTypes.GoodRange
import AlgebraicFPP.HCRealization
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hb : RationalComodule.IsLinearlyReductive.{0} B)

local notation "H" => ambient P ha
local notation "R" => ambientPresentation P ha
local notation "I" => induced Q ha hb

/-- The good-range step in Lemmas 3.4 and 3.5 for the designated
Harish-Chandra module. Irreducibility of the induction is explicit. -/
theorem goodRange_of_simple_subquotient (Z : GK.{0} (levi Q hb))
    (param : Module.Dual ℂ Q.C.h)
    (hZ : IsHarishChandraModule (levi Q hb) Z.compactAction Z.lieAction)
    (hs : Simple Z)
    (hχ : letI := restrictedPresentation Q hb; Q.HasLeviInfinitesimalCharacter Z param)
    (hpos : ∀ β, 0 < Q.shiftedPairing param β)
    (X : HC.{0} H) (hX : Simple X) (hM : Simple (I Q.degree Z))
    (hsub : X.obj.IsSubquotient (I Q.degree Z)) :
    letI := R
    HasProperGoodRangeRealization (R) X ∧ HasProperWeaklyGoodRangeRealization (R) X := by
  letI := R
  letI := restrictedPresentation Q hb
  letI : Simple X.obj := (HC.simple_iff X).mp hX
  let W : HC.{0} (levi Q hb) := ⟨Z, Z.isHC_iff.mpr hZ⟩
  have hw : Simple W := (HC.simple_iff W).mpr hs
  have hm := (isCohomologicallyInduced_iff_hc Q ha hb Q.degree Z X).mpr hsub.nonempty_iso
  have h : HasProperGoodRangeRealization (R) X :=
    ⟨B, inferInstance, inferInstance, Q, restrictedPresentation Q hb, W, param, hw, hχ, hpos,
      (Q.isCohomologicallyInduced_iff_nonempty_iso_right Q.degree Z X.obj).mp hm⟩
  exact ⟨h, h.weaklyGood⟩

end ClassicalFPP.ABPTV
