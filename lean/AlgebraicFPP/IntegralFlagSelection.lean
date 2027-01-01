import SharedGK.Modules.Basic
import AlgebraicFPP.SpinInitialProjection
import AlgebraicFPP.RestrictedLongImage

/-! A stationary projector in the full standard module with nonzero action on the chosen type. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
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
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

open SectionFour SignedOrder Representations
variable {E : Type} [AddCommGroup E] [Module ℂ E] {μ : CompactType A}
    {X Y : Ray → Representations.{0} P.pairCoordinates}
    {ev : ∀ t, (X t).V →ₗ[ℂ] E}
namespace TemperedStage
variable (N : TemperedStage (P := P) X ev)

theorem selected_operator
    (K : ABPTV.CompactRealization A)
    (D : CompactWeightData P)
    (L : ∀ t, X t ⟶ Y t)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (X t) (ev t))
    (hl : D.IsLowest (X origin).coaction μ)
    (hpos : ∀ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (q : N.Z ⟶ U),
      U.IsIrreducible → i ≫ q = 𝟙 U →
      D.IsLowest ((N.inductionAt origin).obj U).coaction μ → ∀ t,
        SectionThree.PositiveLanglandsImage D (N.inclusion i t ≫ L t))
    (j : ∀ t, letI := (X t).coaction
              letI := (X origin).coaction
              TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (X t).V (X origin).V)
    (hj : ∀ t, Function.Bijective (j t))
    (he : ∀ t v, ev origin (j t v) = ev t v) :
    ∃ π : ∀ t, X t ⟶ X t,
      (∀ t v, linearMap (π origin) (j t v) = j t (linearMap (π t) v)) ∧
      (∀ t, (intertwinerImage (π t ≫ L t)).IsIrreducible) ∧
      ∀ t, letI := μ.action
           letI := (X t).coaction
           ∃ (f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) (X t).V)
             (v : Fin μ.dim → ℂ), linearMap (π t ≫ L t) (f v) ≠ 0 := by
  obtain ⟨U,i,q,hs,hiq,hm⟩ := N.select (hE origin) hl
  let π (t) := N.projection q t ≫ N.inclusion i t
  have hπ (t v) : linearMap (π origin) (j t v) = j t (linearMap (π t) v) := by
    unfold π
    rw [N.projector,N.projector]
    exact N.stationary hE (q ≫ i) t (j t) (he t) v
  let himg := fun (t : Ray) ↦
    (by
    have hlu := lowest_on_fixed_summand (N.inclusion i t) (N.projection q t)
      (N.inclusion i origin) (N.projection q origin) (N.split i q hiq t)
      (N.split i q hiq origin) (j t) (hj t) (hπ t) hm
    have hc := hpos U i q hs hiq hm t
    exact projected_long_retains K.linearlyReductive μ (N.inclusion i t) (N.projection q t)
      (N.split i q hiq t) (L t) hc.irreducible (hc.retainsLowest μ hlu))
  exact ⟨π,hπ,fun t ↦ (himg t).1,fun t ↦ (himg t).2⟩

#print axioms selected_operator
end TemperedStage
end ClassicalFPP.SectionSeven
