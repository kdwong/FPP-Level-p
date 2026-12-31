import AlgebraicFPP.SpinTemperedProjection
import AlgebraicFPP.SpinTemperedSelection
import AlgebraicFPP.SpinSelectedLong

/-! Selection of the long image at a single chamber on a fixed face. -/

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
  {c : ℕ} {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}

open SignedOrder
variable (D : CompactWeightData P)
  {M : Ray → Grade c → Representations.{0} P.pairCoordinates}
  {E : Type} [AddCommGroup E] [Module ℂ E] {ev : ∀ t a, (M t a).V →ₗ[ℂ] E}
  (R : CompactIdentifications (S := M) ev) (B : AlgebraicKnappSteinFamily M)
  (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)


/-- Only the restriction to a summand whose induction contains the
prescribed lowest type is used. The grading and refinement are fixed. -/
theorem spin_projection_at_initial (a₀ : Grade c) (ha : a₀.val = y)
    (r : Refines a₀ x I)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a₀) (ev t a₀))
    (hl : D.IsLowest (M origin a₀).coaction μ)
    (hsub : ∀ t, Representations.IsSubquotient (M t a₀) (S t))
    (N : TemperedStage (P := P) (fun t ↦ M t a₀) (fun t ↦ ev t a₀))
    (hpos : ∀ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (p : N.Z ⟶ U),
      U.IsIrreducible → i ≫ p = 𝟙 U →
      D.IsLowest ((N.inductionAt origin).obj U).coaction μ → ∀ t,
        SectionThree.PositiveLanglandsImage D
          (N.inclusion i t ≫ B.operator t a₀ (SignedOrder.opposite a₀)
            (reg t a₀ (SignedOrder.opposite a₀) (r.forward _ t.property _)))) :
    ∃ π : ∀ t a, M t a ⟶ M t a,
      (∀ a : Grade c, a.val = y → ∀ t v,
        Representations.linearMap (π origin a) (R.j t a v) =
          R.j t a (Representations.linearMap (π t a) v)) ∧
      SelectedSpinImage (P := P) x y I μ S B reg π := by
  obtain ⟨U,i,p,hu,hip,hμ⟩ := N.select (hE origin) hl
  let π : ∀ t a, M t a ⟶ M t a := fun t a ↦
    if e : a₀ = a then e ▸ N.induce (p ≫ i) t else 𝟙 _
  have eq (t) : π t a₀ = N.induce (p ≫ i) t := by simp [π]
  have hp (a : Grade c) (he : a.val = y) (t : Ray) (v : (M t a).V) :
      Representations.linearMap (π origin a) (R.j t a v) =
        R.j t a (Representations.linearMap (π t a) v) := by
    have e : a = a₀ := Subtype.ext (he.trans ha.symm)
    subst a
    rw [eq,eq]
    exact N.stationary hE (p ≫ i) t (R.j t a₀) (R.preserves t a₀) v
  refine ⟨π,hp,selectedSpinImage_of_tempered D R B reg π hp ?_⟩
  intro a he _
  have e : a = a₀ := Subtype.ext (he.trans ha.symm)
  subst a
  exact ⟨fun t ↦ (N.inductionAt t).obj U,N.inclusion i,N.projection p,hμ,
    fun t ↦ ⟨N.split i p hip t,(N.projector i p t).trans (eq t).symm,
      hsub t,hpos U i p hu hip hμ t⟩⟩

end ClassicalFPP.SectionSeven
