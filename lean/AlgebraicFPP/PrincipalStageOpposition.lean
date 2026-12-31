import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalOppositeQuotient
import AlgebraicFPP.SpinTemperedFace

/-! The same simple summand contributes the prescribed compact type in the two opposite realizations. -/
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


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {M : Ray → SignedOrder.Grade c → Representations.{0} P.pairCoordinates}
  {E : Type} [AddCommGroup E] [Module ℂ E] {ev : ∀ t a, (M t a).V →ₗ[ℂ] E}
  (R : SignedOrder.CompactIdentifications (S := M) ev)
  (D : CompactWeightData P) {a : SignedOrder.Grade c}

local notation "N" => (fun t ↦ M t a)

include R in
theorem stage_opposition {T : Ray → Representations.{0} P.pairCoordinates}
    (L : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a))
    (B : ∀ t, M t a ⟶ T t)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hl : D.IsLowest (M origin a).coaction μ)
    (hp : ∀ (U : Representations.{0} L.M) (i : U ⟶ L.Z) (p : L.Z ⟶ U),
      U.IsIrreducible → i ≫ p = 𝟙 U →
      ∀ t, SectionThree.PositiveLanglandsImage D (L.inclusion i t ≫ B t))
    (hu : ∀ (U : Representations.{0} L.M) (i : U ⟶ L.Z) (p : L.Z ⟶ U),
      U.IsIrreducible → i ≫ p = 𝟙 U →
        let Y := fun t ↦ intertwinerImage (L.inclusion i t ≫ B t)
        Nonempty (twisted C (Y origin) ≅ Y origin) →
        ∀ t, Nonempty (twisted C (Y t) ≅ Y t)) :
    OddOpposition (P := P) K x I ε δ X μ (N) := by
  obtain ⟨U,i,p,hU,hip,h₀⟩ := L.select (hE origin) hl
  have hg := hp U i p hU hip
  refine opposition_of_quotients K C (Y := fun t ↦ intertwinerImage (L.inclusion i t ≫ B t))
    (fun t ↦ (hg t).irreducible) ?_ ?_ (hu U i p hU hip)
  · intro t
    have hleft : Function.LeftInverse (linearMap (L.projection p t))
        (linearMap (L.inclusion i t)) :=
      fun v ↦ LinearMap.congr_fun (congrArg linearMap (L.split i p hip t)) v
    exact ⟨_,L.inclusion i t,intertwinerToImage _,hleft.injective,intertwinerToImage_surjective _⟩
  · intro t
    apply (hg t).retainsLowest
    refine lowest_on_fixed_summand (L.inclusion i t) (L.projection p t)
      (L.inclusion i origin) (L.projection p origin) (L.split i p hip t)
      (L.split i p hip origin) (R.j t a) (R.bijective t a) ?_ h₀
    rw [L.projector i p origin,L.projector i p t]
    exact L.stationary hE (p ≫ i) t (R.j t a) (R.preserves t a)

#print axioms stage_opposition
end ClassicalFPP.SectionSeven
