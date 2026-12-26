import ClassicalFPP.SectionFourTrivialPrescribedIntermediateLocalShift

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem linearMap_twistedTransport_apply
    {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : PairCoordinates B g} (χ : PairCharacter P) {X Y X' Y' : GKModule P}
    (e : pairCharacterTwist χ X ≅ X') (f : pairCharacterTwist χ Y ≅ Y') (M : X ⟶ Y)
    (u : X.V) :
    GKModule.linearMap (e.inv ≫ (characterTwistFunctor χ).map M ≫ f.hom)
        (GKModule.linearMap e.hom u) = GKModule.linearMap f.hom (GKModule.linearMap M u) := by
  let M' := (characterTwistFunctor χ).map M
  change GKModule.linearMap (e.hom ≫ e.inv ≫ M' ≫ f.hom) u =
    GKModule.linearMap (M' ≫ f.hom) u
  rw [← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp] <;> rfl

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "E" => S.map (plateauTrivialLineAxis e)

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : GKModule (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation:max "T₀" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z false t v
local notation:max "T₁" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z true t v
local notation:max "F₀" t:arg v:arg => prescribedIntermediateLocalShift e d hd he S s href Z false t v
local notation:max "F₁" t:arg v:arg => prescribedIntermediateLocalShift e d hd he S s href Z true t v

/-- The moving determinant twist transports the normalized operator
on the two local modules at the initial parameter. -/
def prescribedIntermediateTwistedOperator (t : J → ℂ)
    (M : T₀ t 0 ⟶ T₁ t 0) (v : ℂ) : T₀ t v ⟶ T₁ t v :=
  (prescribedIntermediateLocalTwistIso e d hd he S s href Z false t v).inv ≫
    (characterTwistFunctor (trivialLineMovingLeviCharacter E v)).map M ≫
    (prescribedIntermediateLocalTwistIso e d hd he S s href Z true t v).hom

set_option maxHeartbeats 800000 in
theorem prescribedIntermediateTwistedOperator_apply_shift (t : J → ℂ)
    (M : T₀ t 0 ⟶ T₁ t 0) (v : ℂ) (u : (T₀ t 0).V) :
    GKModule.linearMap (prescribedIntermediateTwistedOperator e d hd he S s href Z t M v)
        (F₀ t v u) = F₁ t v (GKModule.linearMap M u) := by
  let e₀ := prescribedIntermediateLocalTwistIso e d hd he S s href Z false t v
  let e₁ := prescribedIntermediateLocalTwistIso e d hd he S s href Z true t v
  have hSource : GKModule.linearMap e₀.hom u = F₀ t v u := rfl
  have hTarget : GKModule.linearMap e₁.hom (GKModule.linearMap M u) =
      F₁ t v (GKModule.linearMap M u) := rfl
  rw [← hSource, ← hTarget]
  exact linearMap_twistedTransport_apply (trivialLineMovingLeviCharacter E v) e₀ e₁ M u

end ClassicalFPP.SectionFour
