import AlgebraicFPP.RelativeDegreeLift
import AlgebraicFPP.RelativeHighestDegree
import AlgebraicFPP.Symplectic.Radicals
import ClassicalFPP.CompactChamberHalfSum

/-! Relative induction from a subquotient with the specified shifted lowest type. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.NestedNormalizedParabolicData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "R" => N.relative
local notation "Y" n:arg Z:arg => ((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z

/-- If the prescribed fine and coarse highest weights have the same
noncompact shift to the ambient compact Cartan, replacing the fine
coefficient by a representation containing it as a subquotient retains
the given irreducible constituent of the relative induction. -/
theorem relative_subquotient_of_subquotient
    (hc : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    {U V : Representations.{0} Q₁.leviPair} {Z : Representations.{0} Q₂.leviPair}
    (hz : Z.IsIrreducible)
    (hs : Representations.IsSubquotient Z (Y ((R).degree) U))
    {τ : LeviCompactType B₁} {ξ : C₁.Weight} (hτ : C₁.IsLeviLowest U τ ξ)
    {σ : LeviCompactType B₂} {ζ : C₂.Weight} (hσ : C₂.IsLeviLowest Z σ ζ)
    (hshift : ξ + C₁.noncompactShift = ζ + C₂.noncompactShift)
    {φ : Module.Dual ℂ Q₁.C.h} (hχ : Q₁.HasLeviInfinitesimalCharacter U φ)
    (hUV : Representations.IsSubquotient U V) :
    Representations.IsSubquotient Z (Y ((R).degree) V) := by
  obtain ⟨p,_,hcen⟩ := hχ
  obtain ⟨s,hU⟩ := Q₁.exists_gradingInLevi_scalar_of_infinitesimalCharacter U.action _ hcen
  have he := C₁.grading_scalar_eq_of_leviHighestWeight U τ ξ hτ.2.1 hτ.1 s hU
  subst s
  refine N.relative_selected_of_degree C₁ C₂ hc hz _ hU hs ?_ hUV
  intro W hW n hn
  have hu := Q₁.nested_radical_le Q₂ N.commonCartan N.levi_le
  have hsum := Q₁.nested_radical_split Q₂ N.commonCartan N.levi_le N.parabolic_le
  have e := N.degree_of_highest_grading C₁ C₂ hu hsum W Z n hn σ hσ.1 ζ hσ.2.1
    _ ξ ζ rfl hshift hW rfl
  exact e.trans (N.degree_of_highest_grading C₁ C₂ hu hsum U Z (R).degree hs
    σ hσ.1 ζ hσ.2.1 _ ξ ζ rfl hshift hU rfl).symm

/-- The shifted-weight equations used in the first-level calculation
give the required equality of the two noncompact shifts. -/
theorem equality_of_shifted_equations
    (m ξ ζ : C₁.Weight)
    (hξ : ξ + 2 • C₁.leviRhoCompact = m - 2 • (Q₁.rhoU.comp C₁.includeCompact))
    (hζ : ζ + 2 • C₂.leviRhoCompact = m - 2 • (Q₂.rhoU.comp C₂.includeCompact)) :
    ξ + C₁.noncompactShift = ζ + C₂.noncompactShift := by
  have ha := C₁.shifted_compact_weight_eq _ ξ rfl
  have hb := C₂.shifted_compact_weight_eq _ ζ rfl
  rw [hξ] at ha
  rw [hζ] at hb
  exact add_right_cancel ((sub_left_inj.mp ha).symm.trans (sub_left_inj.mp hb))

end SectionFour.NestedNormalizedParabolicData

end ClassicalFPP
