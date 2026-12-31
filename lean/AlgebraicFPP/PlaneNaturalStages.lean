import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveStages
import AlgebraicFPP.PlaneSortedInduction

/-! Restriction to any simple summand by naturality on the zero face. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}

open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)


/-- Naturality in the coarse coefficient on a reordering which
preserves the zero face. -/
def Natural (R : M t d ⟶ M t a) : Prop :=
  ∀ q : N.Z ⟶ N.Z,
    (L.e.hom ≫ L.induction.map q ≫ L.e.inv) ≫ R = R ≫ N.induce q t

theorem restrict_summand {R : M t d ⟶ M t a} (hip : i ≫ p = 𝟙 U)
    (h : L.Natural R) : L.Restricts i p R := by
  have he : (L.proj p ≫ L.incl i) ≫ R = R ≫ (N.projection p t ≫ N.inclusion i t) := by
    rw [N.projector,← h]
    simp only [proj,incl,Category.assoc,Functor.map_comp]
  refine ⟨L.incl i ≫ R ≫ N.projection p t,?_,?_⟩
  · rw [Category.assoc,Category.assoc,← he,← Category.assoc,← Category.assoc,
      L.retract i p hip,Category.id_comp]
  rw [← Category.assoc,← Category.assoc,he,Category.assoc,
    Category.assoc,N.split i p hip,Category.comp_id]

#print axioms restrict_summand
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
