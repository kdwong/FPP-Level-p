import AlgebraicFPP.SpinPositiveSeries
import AlgebraicFPP.SpinSummandLowest
import AlgebraicFPP.SpinCompactIdentifications
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! The positive standard image on one tempered summand. -/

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
  (π : ∀ t a, M t a ⟶ M t a)

/-- The summand is selected at the initial parameter. At later parameters
it suffices that the projection is unchanged on the compact realization.
The only assertion on the long operator restricted to this summand is
the positive Langlands image theorem of Section 2.3. -/
theorem selectedSpinImage_of_tempered
    (hp : ∀ a : Grade c, a.val = y → ∀ t v,
      Representations.linearMap (π origin a) (R.j t a v) =
        R.j t a (Representations.linearMap (π t a) v))
    (hs : ∀ a : Grade c, a.val = y → ∀ r : Refines a x I,
      ∃ (T : Ray → Representations.{0} P.pairCoordinates)
        (j : ∀ t, T t ⟶ M t a) (p : ∀ t, M t a ⟶ T t),
        D.IsLowest (T origin).coaction μ ∧
        ∀ t, j t ≫ p t = 𝟙 (T t) ∧ p t ≫ j t = π t a ∧
          Representations.IsSubquotient (M t a) (S t) ∧
          SectionThree.PositiveLanglandsImage D (j t ≫ B.operator t a (SignedOrder.opposite a)
            (reg t a (SignedOrder.opposite a) (r.forward _ t.property _)))) :
    SelectedSpinImage (P := P) x y I μ S B reg π := by
  intro a ha r t
  obtain ⟨T,j,p,hl,ht⟩ := hs a ha r
  obtain ⟨hsplit,hproj,hsub,hpos⟩ := ht t
  have hμ := lowest_on_fixed_summand (j t) (p t) (j origin) (p origin)
    hsplit (ht origin).1 (R.j t a) (R.bijective t a)
    (by rw [hproj,(ht origin).2.1]; exact hp a ha t) hl
  let f := B.operator t a (SignedOrder.opposite a)
    (reg t a (SignedOrder.opposite a) (r.forward _ t.property _))
  have hq : Function.Surjective (Representations.linearMap (p t)) := fun z ↦
    ⟨Representations.linearMap (j t) z,LinearMap.congr_fun (congrArg Representations.linearMap hsplit) z⟩
  obtain ⟨e,_⟩ := Representations.exists_intertwinerImageIso_of_factorization
    (p t) (j t ≫ f) (𝟙 _) hq (by rw [Representations.linearMap_id]; exact Function.injective_id)
  refine ⟨hsub,Representations.intertwinerImage (j t ≫ f),?_,hpos.irreducible,
    hpos.retainsLowest μ hμ⟩
  change Nonempty (Representations.intertwinerImage (π t a ≫ f) ≅ _)
  rw [← hproj,Category.assoc]
  rw [Category.comp_id] at e
  exact ⟨e⟩

end ClassicalFPP.SectionSeven
