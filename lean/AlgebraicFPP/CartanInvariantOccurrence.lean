import SharedGK.Modules.Basic
import AlgebraicFPP.HermitianOccurrence
import AlgebraicFPP.PointwiseCriterion

/-! Cartan-twist invariance gives the Hermitian occurrence used in Theorem 3.12. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionThree
open ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
    (hP : P.AdjointDefinedOverReal)

/-- A Cartan-invariant simple constituent carrying the chosen compact type
satisfies the Hermitian occurrence condition once the criterion is known
on that constituent. -/
theorem HermitianOccurrence.of_cartan_invariant
    {S : Representations.{0} P.pairCoordinates} {μ : CompactType A₀}
    (Y : HC.{0} R.pair) (hs : Simple Y) (hsub : GK.IsSubquotient Y.obj S)
    (ho : μ.Occurs (inCoordinates R Y).coaction)
    (hc : SectionSeven.HermitianCriterionAt hP (inCoordinates R Y))
    (ht : IsIsomorphicToCartanTwist (P := P) R Y) :
    HermitianOccurrence (P.pairCoordinatesConjugation hP) S μ := by
  obtain ⟨H,hH⟩ := hc.mp ((SectionSeven.twistInvariant_iff_cartan (P := P) Y).mpr ht)
  refine ⟨Y,hs,hsub,ho,H,?_⟩
  intro hz
  obtain ⟨j,hj⟩ := ho
  apply hj
  apply LinearMap.ext
  intro u
  exact hH.1 (j u) fun w ↦ LinearMap.congr_fun (LinearMap.congr_fun hz (j u)) w

end ClassicalFPP.SectionThree
