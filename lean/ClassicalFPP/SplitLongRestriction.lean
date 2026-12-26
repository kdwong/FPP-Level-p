import ClassicalFPP.SplitPositiveImage

/-! Naturality at the positive long element, with the unitary
intertwiner in the zero-parameter Levi kept separate. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {c d u : Fin n → ℝ} {D : SplitFibre d}
    {N : NormalizedData (originalSymplecticCartanPair n).pairCoordinates (lemma47SplitLeviPair c)}
    {χ : PairCharacter N.parabolicData.parabolicPair}

/-- The positive standard integral acts functorially on the tempered
inducing representation. At a weak parameter the change between
opposite refinements of the zero Levi is an isomorphism. -/
def LongRestriction (R : SplitStage D c)
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    (u : Fin n → ℝ) {Y : GKModule.{0} P}
    (T : (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard ⟶ Y) : Prop :=
  ∃ (N' : NormalizedData P (L c)) (χ' : PairCharacter N'.parabolicData.parabolicPair),
    SplitOuter c (-c) u N' χ' ∧
    let G := N.parameterFunctor χ (P₀).preservesBracket
    let G' := N'.parameterFunctor χ' (P₀).preservesBracket
    ∃ (a : G.obj R.standard ⟶ G'.obj R.standard) (e : G'.obj R.standard ≅ Y),
      T = a ≫ e.hom ∧
      ∀ {U : GKModule.{0} (L c)} (i : U ⟶ R.standard),
        (∃ q : R.standard ⟶ U, i ≫ q = 𝟙 U) → U.IsIrreducible →
        ∃ a₀ : G.obj U ⟶ G'.obj U, a₀ ≠ 0 ∧ G.map i ≫ a = a₀ ≫ G'.map i

set_option maxHeartbeats 110000

private theorem injective_of_retraction {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {Q : PairCoordinates A g}
    {X Y : GKModule.{0} Q} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) :
    Function.Injective (GKModule.linearMap i) := by
  apply Function.LeftInverse.injective (g := GKModule.linearMap r)
  intro x
  have e := congrArg GKModule.linearMap h
  rw [GKModule.linearMap_comp, GKModule.linearMap_id] at e
  exact LinearMap.congr_fun e x

private theorem opposite_factor_aux
    {A C g₁ g₂ : Type} [CommRing A] [CommRing C] [HopfAlgebra ℂ A] [HopfAlgebra ℂ C]
    [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    {Q : PairCoordinates A g₁} {Q' : PairCoordinates C g₂}
    (G G' : GKModule.{0} Q ⥤ GKModule.{0} Q') {U V : GKModule.{0} Q}
    {Y : GKModule.{0} Q'} {T : G.obj V ⟶ Y}
    (a : G.obj V ⟶ G'.obj V) (e : G'.obj V ≅ Y) (hT : T = a ≫ e.hom)
    (i : U ⟶ V) (hi : ∃ q : V ⟶ U, i ≫ q = 𝟙 U)
    (hf : ∃ a₀ : G.obj U ⟶ G'.obj U, a₀ ≠ 0 ∧ G.map i ≫ a = a₀ ≫ G'.map i) :
    ∃ (a₀ : G.obj U ⟶ G'.obj U) (j : G'.obj U ⟶ Y),
      a₀ ≠ 0 ∧ Function.Injective (GKModule.linearMap j) ∧ G.map i ≫ T = a₀ ≫ j := by
  obtain ⟨a₀, ha, hnat⟩ := hf
  obtain ⟨q, hq⟩ := hi
  refine ⟨a₀, G'.map i ≫ e.hom, ha, ?_, ?_⟩
  · apply injective_of_retraction _ (e.inv ≫ G'.map q)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← G'.map_comp, hq, G'.map_id]
  · rw [hT, ← Category.assoc, hnat, Category.assoc]

/-- The map into the whole opposite induction is split injective on
the target of each constituent operator. -/
theorem LongRestriction.onSummands {R : SplitStage D c} {Y : GKModule.{0} P}
    {T : (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard ⟶ Y}
    (h : LongRestriction R N χ u T) :
    OnOppositeSummands R N χ u T := by
  obtain ⟨N', χ', hN', a, e, hT, hf⟩ := h
  refine ⟨N', χ', hN', ?_⟩
  intro U i hi hu
  exact opposite_factor_aux (N.parameterFunctor χ (P₀).preservesBracket)
    (N'.parameterFunctor χ' (P₀).preservesBracket) a e hT i hi (hf i hi hu)

/-- The positive image attached to a summand, as a submodule of the
full opposite induction. -/
theorem LongRestriction.positive {R : SplitStage D c} {Y : GKModule.{0} P}
    {T : (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard ⟶ Y}
    (h : LongRestriction R N χ u T)
    (hr : RelativeSplitInduction d c R.data R.twist D.module)
    (hn : SplitOuter c c u N χ) (hpos : ∀ i j, w c i < w c j ↔ w u i < w u j)
    {k : ℕ} {U : Fin k → GKModule.{0} (L c)}
    (b : Bicone U) (hi : ∀ i, (U i).IsIrreducible) (e : R.standard ≅ b.pt) (t : Fin k) :
    SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
      ((N.parameterFunctor χ (P₀).preservesBracket).map (b.ι t ≫ e.inv) ≫ T) :=
  h.onSummands.bicone hr hn hpos b hi e t

end ClassicalFPP.SectionFour
