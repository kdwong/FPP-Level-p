import AlgebraicFPP.Symplectic.InducedLowestProjection
import AlgebraicFPP.Symplectic.PositiveImageInChambers
import ClassicalFPP.OrdinaryInductionEvaluation

/-! A lowest compact type selects one simple constituent common to
all chambers through the positive long intertwiner. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {S T : Representations.{0} P.pairCoordinates} {δ : CompactType A₀}

open ClassicalFPP.SectionFour

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {Q : GKCoordinates B l} [Q.Presentation] {Z : Representations.{0} Q}
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates Q)
  (χ : PairCharacter N.parabolicData.parabolicPair)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

local notation "F" => N.parameterFunctor χ P.preservesBracket

theorem normalized_positive_selection {ι : Type}
    (R : ι → Representations.{0} P.pairCoordinates)
    (L : S ⟶ T) (hf : ∀ i, ∃ (f : S ⟶ R i) (g : R i ⟶ T), L = f ≫ g)
    (hl : D.IsLowest S.coaction δ) (hZ : Z.LocallyFiniteSum) (e : S ≅ (F).obj Z)
    {V W : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (a : Z.V →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (c : S.V →ₗ[ℂ] W)
    (he : b.comp (a.comp ((N.parameterEvaluation P.preservesBracket χ Z).comp
      (Representations.linearMap e.hom))) = c)
    (hd : CompactEvaluationDetermines S c)
    (hp : ∀ {U : Representations.{0} Q} (j : U ⟶ Z), U.IsIrreducible →
      (∃ p : Z ⟶ U, j ≫ p = 𝟙 U) →
      SectionThree.PositiveLanglandsImage D ((F).map j ≫ e.inv ≫ L)) :
    ∃ J : Representations.{0} P.pairCoordinates,
      J.IsIrreducible ∧ δ.Occurs J.coaction ∧ ∀ i, J.IsSubquotient (R i) := by
  rw [← he] at hd
  obtain ⟨U,j,p,hi,hj,hU⟩ :=
    select_induced_lowest hl hZ (F) e (N.parameterEvaluation P.preservesBracket χ)
      (fun f ↦ N.parameterEvaluation_map P.preservesBracket χ Z f) (b.comp a) hd
  exact positive_image_in_chambers R L hf ((F).map j ≫ e.inv) hU
    (by rw [Category.assoc]; exact hp j hi ⟨p,hj⟩)

end ClassicalFPP.SectionFive
