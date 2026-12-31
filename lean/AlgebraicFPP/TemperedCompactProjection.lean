import AlgebraicFPP.SpinTemperedProjection
import AlgebraicFPP.SpinTemperedSelection
import AlgebraicFPP.SpinSummandLowest
import AlgebraicFPP.RestrictedLongImage

/-! Selection of a single tempered summand on an ordinary ray. -/
noncomputable section
open CategoryTheory LieAlgebra Representation Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.TemperedStage
open SectionFour SectionFive RationalComodule Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E V K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [Group K]
  {X : Ray → Representations.{0} P.pairCoordinates}
  {ev : ∀ t, (X t).V →ₗ[ℂ] E} (D : TemperedStage (P := P) X ev)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  {ρ : Representation ℂ K V}
  (p : ∀ t, ρ.Equiv ((pointRepresentation (X t).coaction).comp κ))

include hk in
/-- Choose the tempered summand at zero. In compact coordinates its
projection is independent of the parameter, and the selected lowest
type remains lowest on the summand at every parameter. -/
theorem select_on_ray {W : CompactWeightData P} {μ : CompactType A}
    (h : ∀ t, CompactEvaluationDetermines (X t) (ev t))
    (hp : ∀ t v, ev origin (p origin v) = ev t (p t v))
    (hl : W.IsLowest (X origin).coaction μ) :
    ∃ (U : Representations.{0} D.M) (i : U ⟶ D.Z) (q : D.Z ⟶ U) (L : ρ.IntertwiningMap ρ),
      U.IsIrreducible ∧ i ≫ q = 𝟙 U ∧
      (∀ t, W.IsLowest ((D.inductionAt t).obj U).coaction μ) ∧
      ∀ t v, linearMap (D.projection q t ≫ D.inclusion i t) (p t v) = p t (L v) := by
  obtain ⟨U,i,q,hs,hiq,hlow⟩ := D.select (h origin) hl
  let L := (p origin).symm.toIntertwiningMap.comp
    ((restrictMorphism κ (D.induce (q ≫ i) origin)).comp (p origin).toIntertwiningMap)
  let e (t) := (p t).symm.trans (p origin)
  let j (t) := (restrictionHomEquiv κ hk (X t).coaction (X origin).coaction).symm
    (e t).toIntertwiningMap
  have hj (t v) : j t (p t v) = p origin v :=
    congrArg (p origin) ((p t).toLinearEquiv.symm_apply_apply v)
  have hc (t z) : linearMap (D.induce (q ≫ i) origin) (j t z) =
      j t (linearMap (D.induce (q ≫ i) t) z) := by
    apply D.stationary h (q ≫ i) t (j t) _ z
    intro w
    obtain ⟨v,he⟩ := (p t).toLinearEquiv.surjective w
    change p t v = w at he
    rw [← he,hj,hp]
  refine ⟨U,i,q,L,hs,hiq,?_,?_⟩
  · intro t
    exact lowest_on_fixed_summand (D.inclusion i t) (D.projection q t)
      (D.inclusion i origin) (D.projection q origin) (D.split i q hiq t)
      (D.split i q hiq origin) (j t) (e t).toLinearEquiv.bijective
      (by rw [D.projector,D.projector]; exact hc t) hlow
  intro t v
  rw [D.projector]
  have hot := hc t (p t v)
  rw [hj] at hot
  apply (show Function.Injective (j t) from (e t).toLinearEquiv.injective)
  rw [hj,← hot]
  exact ((p origin).toLinearEquiv.apply_symm_apply _).symm

end ClassicalFPP.SectionSeven.TemperedStage
