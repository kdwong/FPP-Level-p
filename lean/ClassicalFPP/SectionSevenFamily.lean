import AlgebraicFPP.PointwiseCriterion
import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenRank
import ClassicalFPP.SectionSevenEvaluation
import ClassicalFPP.SectionSixFamilyForms
import ClassicalFPP.SectionSixSymmetricAction
import ClassicalFPP.SectionSixPairSigns
import ClassicalFPP.SectionSixOccurrence

/-! The common algebraic deformation for the two spin cases. -/

noncomputable section
open Langlands.HarishChandra
open Representation Module Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (CompactRealization ResidualSigns)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1550000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra
variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates} {δ : CompactType A}

/-- The standard algebraic modules S, their selected irreducible
subquotients J, and their common compact realization. -/
structure Family (P : CartanPair A g) [ρP : P.pairCoordinates.Presentation] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (S J : Ray → Representations.{0} P.pairCoordinates) (δ : CompactType A) where
  real : P.AdjointDefinedOverReal
  criterion : ∀ t, HermitianCriterionAt (P := P) real (J t)
  action : CompactAction κ (P.pairCoordinatesConjugation real) S
  separates : SeparatingPointFamily fun k ↦ (κ k).ofConv
  continuous : ∀ a, Continuous fun k ↦ (κ k).ofConv a
  points : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p
  irreducible : ∀ t, (J t).IsIrreducible
  admissible : ∀ t, (J t).IsHarishChandra
  subquotient : ∀ t, Representations.IsSubquotient (J t) (S t)
  lowest : ∀ t, δ.Occurs (J t).coaction
  character : ∀ t, ∃ D : PositiveCartan (ℂ ⊗[ℝ] g), D.HasRealInfinitesimalCharacter (J t).action

namespace Family

variable (F : Family P κ S J δ)

local notation "ρ" => compactAt κ (S origin)
local notation "μ" => typeAt κ δ
local notation "α" => adjointAt κ P.pairCoordinates
local notation "γ" => P.pairCoordinatesConjugation F.real

include F in
theorem occurrence : Occurs (μ) (ρ) :=
  occurs_in_source κ F.separates F.continuous δ (F.subquotient origin) (F.lowest origin)

theorem realization : CompactRealization (γ) :=
  .mk κ F.separates F.continuous (conjugation_fixes_points F.real F.points)

/-- Regularity and the absence of local kernels are used on the
independently chosen factorization. The real detecting direction,
constant dimension, and both signs at zero are conclusions. -/
theorem signs {active sorting : ℝ → Branches}
    (hm : finrank ℂ ((μ).IntertwiningMap (ρ)) = 1)
    (hH : ∀ t, ∃ H : (J t).InvariantHermitianForm (γ), H.toForm.Nondegenerate)
    {τ : CompactType A} (m : (μ).IntertwiningMap (ρ))
    (det : ∃ x : isotypic (typeAt κ τ) ((α).tprod (μ)),
      F.action.ev ((restriction F.action).derivativeMap m x) ≠ 0)
    (L : Factorization (typeAt κ τ) (fun t ↦ compactAt κ (J t)) active sorting)
    (ha : ∀ v, 0 ≤ v → ∀ D u, active v D u → D.Regular u)
    (hs : ∀ v, 0 ≤ v → ∀ D u, sorting v D u → D.Normalized) :
    ResidualSigns (γ) (J origin) δ τ := by
  have hfixed := conjugation_fixes_points F.real F.points
  have hreal : ∀ z, (γ).lie z = complexificationConjugation g z := fun _ ↦ rfl
  let : IsSemisimpleRepresentation (ρ) :=
    restriction_semisimple_of_compactPoints κ F.continuous (S origin).coaction
  let : IsIrreducible (typeAt κ τ) := restriction_irreducible κ F.separates τ.action τ.simple
  obtain ⟨B, hb, hp, hi, sym⟩ := F.action.reference F.separates F.continuous hfixed hreal
  obtain ⟨b, sb, ib, pb⟩ := exists_positive_invariant_form_of_compactPoints κ F.continuous τ.action
  obtain ⟨Y, u, w, hn⟩ := exists_real_detecting_coefficient_of_evaluated_tensor
    (typeAt κ τ) (α) (μ) (ρ) m F.action.direction ((restriction F.action).derivativeMap m)
    ((restriction F.action).derivativeMap_apply m) F.action.ev det b sb pb ib B hb hp hi
  exact F.action.residual_signs F.separates F.continuous hfixed hreal δ τ hm F.irreducible
    F.subquotient F.lowest hH B hb hp hi Y u w (sym Y) hn _ (L.dimension ha hs)

end Family
end ClassicalFPP.SectionSeven
