import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalOppositeQuotient
import AlgebraicFPP.PlaneIntegralSummand
import AlgebraicFPP.SpinTemperedSelection

/-! The positive image and its isomorphism class after restriction of a standard integral. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c ε δ : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}



open Representations

variable (C : CartanEquivariant P)


namespace IntegralComparison
variable {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
    {Q : GKCoordinates B m} [Q.Presentation]
    (F W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    {Z V : Representations.{0} Q} (b : F.obj Z ⟶ W.obj Z)
    {U Y : Representations.{0} P.pairCoordinates}
    {D : CompactWeightData P}

theorem summand (h : Commutes F W b)
    (e : U ≅ F.obj Z) (e' : Y ≅ W.obj Z) (f : U ⟶ Y)
    (hf : f = e.hom ≫ b ≫ e'.inv)
    (i : V ⟶ Z) (p : Z ⟶ V) (hi : i ≫ p = 𝟙 V)
    (hb : SectionThree.PositiveLanglandsImage D (restrict F W b i p)) :
    SectionThree.PositiveLanglandsImage D ((F.map i ≫ e.inv) ≫ f) ∧
      Nonempty (intertwinerImage ((F.map i ≫ e.inv) ≫ f) ≅ intertwinerImage (restrict F W b i p)) := by
  have hm : (W.map i ≫ e'.inv) ≫ (e'.hom ≫ W.map p) = 𝟙 (W.obj V) := by
    rw [Category.assoc,Iso.inv_hom_id_assoc,← W.map_comp,hi,W.map_id]
  have he : Function.Injective (linearMap (W.map i ≫ e'.inv)) :=
    (show Function.LeftInverse (linearMap (e'.hom ≫ W.map p)) (linearMap (W.map i ≫ e'.inv))
      from fun x ↦ LinearMap.congr_fun (congrArg linearMap hm) x).injective
  have hh : (F.map i ≫ e.inv) ≫ f = restrict F W b i p ≫ W.map i ≫ e'.inv := by
    rw [hf,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,natural F W b h i p hi,Category.assoc]
  rw [hh]
  refine ⟨hb.comp_injective _ he,?_⟩
  obtain ⟨j,_⟩ := exists_intertwinerImageIso_of_factorization
    (𝟙 _) (restrict F W b i p) (W.map i ≫ e'.inv)
    (by rw [linearMap_id]; exact Function.surjective_id) he
  rw [Category.id_comp] at j
  exact ⟨j⟩

#print axioms summand
end IntegralComparison
end ClassicalFPP.SectionSeven
