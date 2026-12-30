import AlgebraicFPP.HCObject
import ClassicalFPP.SectionSixCompactAction
import AlgebraicFPP.Symplectic.CompactSubquotient
import AlgebraicFPP.CompactEvaluationMultiplicities
import ClassicalFPP.TensorRepresentationInterchange
import ClassicalFPP.ProductRationalOccurrences
import SharedGK.Subquotients.Subquotients

/-! Simple constituents on a ray with a common compact realization. -/

noncomputable section
open Langlands.HarishChandra CategoryTheory Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, by simp⟩ : Ray)

variable {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {γ : PairConjugation P}
  {S J : Ray → Representations.{0} P}

namespace CompactAction

variable (C : CompactAction κ γ S)

/-- Finite-dimensional evaluation in the common compact realization
implies admissibility at every parameter. -/
theorem finite_multiplicities [Module.Finite ℂ C.F] (t : Ray) :
    FiniteTypeMultiplicities (S t).coaction := by
  let e := (C.E t).symm
  refine Representations.finite_multiplicities_of_evaluation (Z := S t)
    (C.ev.comp e.toLinearEquiv.toLinearMap) ?_
  intro v hv
  apply e.toLinearEquiv.injective
  rw [map_zero]
  apply C.separates
  intro k
  have he : e.toLinearEquiv (compactAt κ (S t) k v) =
      compactAt κ (S o) k (e.toLinearEquiv v) :=
    e.toIntertwiningMap.isIntertwining _ _ k v
  rw [← he]
  obtain ⟨a,ha⟩ := R.point_surjective (κ k).ofConv
  have H := hv a
  rw [← (S t).action_coaction, R.action_apply, ha] at H
  exact H

/-- Every type occurring at the origin occurs in a simple
Harish--Chandra subquotient at each parameter. -/
theorem simple_constituent [Module.Finite ℂ C.F]
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (μ : CompactType A) (ho : Occurs (typeAt κ μ) (compactAt κ (S o))) (t : Ray) :
    ∃ Y : HC.{0} R.pair, Simple Y ∧
      Representations.IsSubquotient (ABPTV.inCoordinates R Y) (S t) ∧
      μ.Occurs (ABPTV.inCoordinates R Y).coaction := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun a b h ↦ hκ a b fun k ↦ h _
  have hμ := (compactType_occurs_iff_point_occurs κ hκ μ (S t).coaction).mpr
    (occurs_target_equiv (C.E t) ho)
  obtain ⟨U,hs,hsub,hU⟩ := Representations.simple_subquotient_of_occurs (S t) hA μ hμ
  have hu := Representations.harishChandra_of_simple_subquotient hs hsub
    (C.finite_multiplicities t)
  let Y : HC.{0} R.pair := ⟨U,U.isHC_iff.mpr hu⟩
  exact ⟨Y,(ABPTV.inCoordinates_simple R Y).mpr hs,hsub,hU⟩

end CompactAction
end ClassicalFPP.SectionSix
