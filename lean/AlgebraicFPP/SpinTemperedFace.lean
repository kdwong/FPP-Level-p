import AlgebraicFPP.SpinTemperedProjection
import AlgebraicFPP.SpinTemperedSelection
import AlgebraicFPP.SpinSelectedLong

/-! The fixed face selects the projection required for the spin line. -/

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

/-- At the initial chamber choose a single simple summand of the
tempered induction. Transport the projection along the whole ray.
No simplicity is required of the long image on the other summands. -/
theorem exists_selected_spin_projection
    (hE : ∀ a t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hs : ∀ a : Grade c, a.val = y →
      D.IsLowest (M origin a).coaction μ ∧
      (∀ t, Representations.IsSubquotient (M t a) (S t)) ∧
      ∃ N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a),
        ∀ (U : Representations.{0} N.M) (i : U ⟶ N.Z) (p : N.Z ⟶ U),
          U.IsIrreducible → i ≫ p = 𝟙 U → ∀ (r : Refines a x I) (t : Ray),
            SectionThree.PositiveLanglandsImage D
              (N.inclusion i t ≫ B.operator t a (SignedOrder.opposite a)
                (reg t a (SignedOrder.opposite a) (r.forward _ t.property _)))) :
    ∃ π : ∀ t a, M t a ⟶ M t a,
      (∀ a : Grade c, a.val = y → ∀ t v,
        Representations.linearMap (π origin a) (R.j t a v) =
          R.j t a (Representations.linearMap (π t a) v)) ∧
      SelectedSpinImage (P := P) x y I μ S B reg π := by
  have select (a : Grade c) : ∃ q : ∀ t, M t a ⟶ M t a, a.val = y →
      (∀ t v, Representations.linearMap (q origin) (R.j t a v) =
        R.j t a (Representations.linearMap (q t) v)) ∧
      ∀ r : Refines a x I, ∃ (T : Ray → Representations.{0} P.pairCoordinates)
        (j : ∀ t, T t ⟶ M t a) (p : ∀ t, M t a ⟶ T t),
        D.IsLowest (T origin).coaction μ ∧
        ∀ t, j t ≫ p t = 𝟙 (T t) ∧ p t ≫ j t = q t ∧
          Representations.IsSubquotient (M t a) (S t) ∧
          SectionThree.PositiveLanglandsImage D (j t ≫ B.operator t a (SignedOrder.opposite a)
            (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))) := by
    by_cases ha : a.val = y
    · obtain ⟨hl,hsub,N,hN⟩ := hs a ha
      obtain ⟨U,i,p,hirr,hspl,hlow⟩ := N.select (hE a origin) hl
      refine ⟨N.induce (p ≫ i),fun _ ↦ ⟨?_,fun r ↦ ?_⟩⟩
      · exact fun t ↦ N.stationary (hE a) (p ≫ i) t (R.j t a) (R.preserves t a)
      exact ⟨fun t ↦ (N.inductionAt t).obj U,N.inclusion i,N.projection p,hlow,
        fun t ↦ ⟨N.split i p hspl t,N.projector i p t,hsub t,hN U i p hirr hspl r t⟩⟩
    exact ⟨fun _ ↦ 𝟙 _,fun h ↦ (ha h).elim⟩
  choose q hq using select
  let π := fun t a ↦ q a t
  exact ⟨π,fun a ha ↦ (hq a ha).1,selectedSpinImage_of_tempered D R B reg π
    (fun a ha ↦ (hq a ha).1) (fun a ha ↦ (hq a ha).2)⟩

end ClassicalFPP.SectionSeven
