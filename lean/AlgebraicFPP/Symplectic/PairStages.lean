import ClassicalFPP.NestedRelativeRightVanishing
import AlgebraicFPP.Symplectic.Radicals

/-! Actual successive induction and compact multiplicities for two
nested parabolics in a common positive system. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "R" => N.relative
local notation:max "U" W:arg =>
  ((R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree).obj W

variable (Z : Representations.{u} Q₁.leviPair) (hZ : Z.IsHarishChandra)
  (lam : Module.Dual ℂ Q₁.C.h) (hχ : Q₁.HasLeviInfinitesimalCharacter Z lam)

include C₁ C₂ hZ hχ in
/-- The normalized cohomological inductions in their middle degrees
agree on a Harish–Chandra module with infinitesimal character. -/
theorem middle_stages :
    Nonempty (Q₁.rightCohomologicalInduction Q₁.degree Z ≅
      Q₂.rightCohomologicalInduction Q₂.degree (U Z)) := by
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C₂.ambientPoints C₂.ambient_isLinearlyReductive
  obtain ⟨E₁⟩ := nonempty_finiteCoalgebraDecomposition C₁.leviPoints C₁.levi_isLinearlyReductive
  obtain ⟨E₂⟩ := nonempty_finiteCoalgebraDecomposition C₂.leviPoints C₂.levi_isLinearlyReductive
  letI := Eₐ.decidable
  letI := E₁.decidable
  letI := E₂.decidable
  let l₁ := CompactHecke.localUnit E₁.summand E₁.internal {E₁.trivial}
  let l₂ := CompactHecke.localUnit E₂.summand E₂.internal {E₂.trivial}
  have hl₁ := CompactHecke.integralAtTrivial_left E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one E₁.summand E₁.internal E₁.trivial E₁.trivial_eq
  have hl₂ := CompactHecke.integralAtTrivial_left E₂.summand E₂.internal E₂.trivial E₂.trivial_eq
  have h₂ := CompactHecke.integralAtTrivial_one E₂.summand E₂.internal E₂.trivial E₂.trivial_eq
  have hu := Q₁.nested_radical_le Q₂ N.commonCartan N.levi_le
  have hsum := Q₁.nested_radical_split Q₂ N.commonCartan N.levi_le N.parabolic_le
  refine ⟨N.rightInductionStagesIsoObj_of_vanishing hu hsum C₂.ambientPoints C₁.leviPoints
    l₁ hl₁ h₁ C₂.leviPoints l₂ hl₂ h₂ Z ?_ ?_⟩
  · exact N.relativeRightInduction_isZero_above_degree C₂.ambientPoints C₁.leviPoints
      C₂.leviPoints l₁ hl₁ h₁ l₂ hl₂ h₂ Z
  · obtain ⟨p,_,hp⟩ := hχ
    obtain ⟨s,hs⟩ := Q₁.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hp
    exact fun b n _ hn ↦ N.outerRightInduction_relative_isZero_above_degree C₂.realAdjoint
      C₂.ambientPoints C₁.leviPoints C₂.leviPoints C₁.levi_isLinearlyReductive C₂.levi_isLinearlyReductive
      Eₐ.summand Eₐ.internal Eₐ.finite E₂.summand E₂.internal E₂.finite Eₐ.trivial Eₐ.trivial_eq
      E₂.trivial E₂.trivial_eq Z (C₁.tangent C₁.compactGrading)
      C₁.levi_inclusion_tangent_compactGrading s hs (fun T _ _ _ c ↦ Z.finite_compactHom hZ T c) b n hn

include C₁ C₂ hZ hχ in
/-- The intermediate cohomology has finite compact multiplicities. -/
theorem relative_finite (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ B₂ T) :
    letI := c; letI := (U Z).coaction; Module.Finite ℂ (Hom ℂ B₂ T (U Z).V) := by
  obtain ⟨p,_,hp⟩ := hχ
  obtain ⟨s,hs⟩ := Q₁.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hp
  exact N.finite_relativeRightInduction_compactHom C₁.leviPoints C₂.leviPoints
    C₁.levi_isLinearlyReductive C₂.levi_isLinearlyReductive Z (C₁.tangent C₁.compactGrading)
    C₁.levi_inclusion_tangent_compactGrading s hs (fun V _ _ _ d ↦ Z.finite_compactHom hZ V d)
    (R).degree T c

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
