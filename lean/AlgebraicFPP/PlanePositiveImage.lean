import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrderedStage
import AlgebraicFPP.PlaneFullBlock
import ClassicalFPP.AlgebraicKnappStein

/-! The two consequences of the positive Langlands image theorem
which are needed after induction in stages. -/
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
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}


namespace PositiveImage
variable {Y Z V W : Representations.{0} P.pairCoordinates}

def Retains (D : CompactWeightData P) (b : V ⟶ W) : Prop :=
  (intertwinerImage b).IsIrreducible ∧
  ∀ τ, D.IsLowest V.coaction τ → τ.Occurs (intertwinerImage b).coaction

theorem of_standard (b : V ⟶ W) (h : SectionThree.PositiveLanglandsImage D b) :
    Retains D b := ⟨h.irreducible,h.retainsLowest⟩

/-- The ungrouped source is identified with the positive induction.
On the target an inclusion suffices. -/
theorem transport (e : Y ≅ V) (b : V ⟶ W) (a : W ⟶ Z)
    (ha : Function.Injective (linearMap a)) (h : Retains D b) :
    Retains D (e.hom ≫ b ≫ a) := by
  have hs : Function.Surjective (linearMap e.hom) := fun v ↦
    ⟨linearMap e.inv v,LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) v⟩
  obtain ⟨u,_⟩ := exists_intertwinerImageIso_of_factorization e.hom b a hs ha
  refine ⟨irreducible_pullback_iso u h.1,?_⟩
  intro τ hτ
  let k := toComoduleHom (morphism_intertwines e.hom)
  have hi : Function.LeftInverse (linearMap e.inv) k := fun v ↦
    LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v
  have hv := (isLowest_iff_of_bijectiveRationalHom D Y.coaction V.coaction k
    ⟨hi.injective,hs⟩ τ).mp hτ
  exact (leviType_occurs_pairIso_iff u ⟨τ.dim,τ.action,τ.simple⟩).mpr (h.2 τ hv)

#print axioms transport
end PositiveImage
end ClassicalFPP.SectionSeven
