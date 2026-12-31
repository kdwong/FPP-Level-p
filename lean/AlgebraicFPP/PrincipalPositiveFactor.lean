import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalRestrictedImage

/-! The Langlands quotient on a tempered summand in a fixed chamber. -/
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
    (F : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    {Z V : Representations.{0} Q}
    {U Y : Representations.{0} P.pairCoordinates}
    {D : CompactWeightData P}


/-- The ordinary long integral factored at a real parameter. The
isomorphism at the target absorbs the inner unitary comparison.
The indicated predicate on a simple summand compares the inducing
datum with its Cartan conjugate. -/
structure PositiveFactor (C : CartanEquivariant P) (D : CompactWeightData P)
    (e : U ≅ F.obj Z) (f : U ⟶ Y) (matchesDatum : Representations.{0} Q → Prop) where
  opposite : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates
  target : Y ≅ opposite.obj Z
  long : F.obj Z ⟶ opposite.obj Z
  formula : f = e.hom ≫ long ≫ target.inv
  commute : Commutes F opposite long
  image : ∀ (V : Representations.{0} Q) (i : V ⟶ Z) (p : Z ⟶ V),
    V.IsIrreducible → i ≫ p = 𝟙 V →
    let b := restrict F opposite long i p
    SectionThree.PositiveLanglandsImage D b ∧
    (Nonempty (twisted C (intertwinerImage b) ≅ intertwinerImage b) ↔ matchesDatum V)

variable {F} {e : U ≅ F.obj Z} {f : U ⟶ Y} {matchesDatum : Representations.{0} Q → Prop}

theorem PositiveFactor.apply (H : PositiveFactor F C D e f matchesDatum)
    (i : V ⟶ Z) (p : Z ⟶ V) (hv : V.IsIrreducible) (hi : i ≫ p = 𝟙 V) :
    let a := (F.map i ≫ e.inv) ≫ f
    SectionThree.PositiveLanglandsImage D a ∧
      (Nonempty (twisted C (intertwinerImage a) ≅ intertwinerImage a) ↔ matchesDatum V) := by
  have hb := H.image V i p hv hi
  obtain ⟨ht,⟨u⟩⟩ := summand F H.opposite H.long H.commute e H.target f H.formula i p hi hb.1
  exact ⟨ht,Iff.trans ⟨twist_across_iso C u,twist_across_iso C u.symm⟩ hb.2⟩

#print axioms PositiveFactor.apply
end IntegralComparison
end ClassicalFPP.SectionSeven
