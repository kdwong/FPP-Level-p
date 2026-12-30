import AlgebraicFPP.CompactLowestTransport
import AlgebraicFPP.CompactAdjointOrbit
import AlgebraicFPP.Symplectic.DominantParameter
import AlgebraicFPP.Main

/-! Independence of both positive Cartans in Theorem 1.1. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
set_option autoImplicit false
set_option maxHeartbeats 820000

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] K)]
  {P : CartanPair K g} {D E : CompactWeightData P}
  {C J : PositiveCartan (ℂ ⊗[ℝ] g)}
  {ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] K)}

/-- Transfer the first-level assertion from one choice of both Cartans to another.
The module and its Hermitian form are unchanged. -/
theorem FirstLevelAssertion.changeCartans (h : FirstLevelAssertion ha D C)
    (hP : P.CompactOrbits) (hD : D.HasKillingNorm) (hE : E.HasKillingNorm)
    (J : PositiveCartan (ℂ ⊗[ℝ] g)) : FirstLevelAssertion ha E J := by
  intro X H Λ hs hH hχ hq hout
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter C Λ
  have hc : HasInfinitesimalCharacter X.obj.lieAction ν.centralCharacter := by
    rw [hν]
    exact hχ
  have ho := (PositiveCartan.outside_iff_of_same_character hν).mpr hout
  rw [← firstLevel_independent hP hD hE (ambientPresentation P ha) X]
  exact h X H ν hs hH hc hq ho

theorem firstLevelAssertion_cartans_iff (hP : P.CompactOrbits)
    (hD : D.HasKillingNorm) (hE : E.HasKillingNorm) (C J : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion ha D C ↔ FirstLevelAssertion ha E J :=
  ⟨fun h ↦ h.changeCartans hP hD hE J,fun h ↦ h.changeCartans hP hE hD C⟩

end ClassicalFPP.ABPTV
