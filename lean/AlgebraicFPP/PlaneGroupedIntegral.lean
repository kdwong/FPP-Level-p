import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneIntegralSummand

/-! Naturality on the common coefficient and restriction of the grouped operator. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}

open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)


variable {B n : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing n] [LieAlgebra ℂ n]
    {Q : GKCoordinates B n} [pQ : Q.Presentation]
    (O : NormalizedData P.pairCoordinates Q)
    (I : NormalizedData Q N.M)
    (χ : PairCharacter O.parabolicData.parabolicPair)

open ClassicalFPP.SectionSeven.Orientation
local notation "inner" => I.parameterFunctor (zeroTwist I) pQ.preservesBracket
local notation "outer" => O.parameterFunctor χ P.preservesBracket
local notation "c₀" => (inner).obj N.Z
local notation "c₁" => (inner).obj U
local notation "evals" => O.StagedEvaluation I P.preservesBracket pQ.preservesBracket
  χ (zeroTwist I)


open IntegralComparison

/-- Restriction in stages through a parabolic with unchanged inner flag. -/
def ThroughCommon (f : M t d ⟶ M t a) : Prop :=
  ∃ b : L.induction.obj N.Z ⟶ (N.inductionAt t).obj N.Z,
    Commutes L.induction (N.inductionAt t) b ∧ f = L.e.hom ≫ b ≫ (N.stages t).inv

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem ThroughCommon.natural {f : M t d ⟶ M t a} (h : L.ThroughCommon f) : L.Natural f := by
  obtain ⟨b,hb,hf⟩ := h
  exact in_stages _ _ _ hb L.e (N.stages t) f hf

/-- Naturality on the whole grouped coefficient. The assertion about
a long image is used only for simple direct summands, and only in
strictly positive order in the quotient by the grouped Levi. -/
structure ThroughGrouped (D : CompactWeightData P) (y : Fin r → ℝ)
    (he : ∀ X, (evals) X L.data L.χ) (f : M t d ⟶ M t u) where
  W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates
  b : (outer).obj (c₀) ⟶ W.obj (c₀)
  w : W.obj (c₀) ≅ M t u
  formula : f = L.e.hom ≫ (Classical.choose (he N.Z)).hom ≫ b ≫ w.hom
  commutes : Commutes (outer) W b
  long : StrictAfterGrouping y d →
    ∀ (V : Representations.{0} Q) (i : V ⟶ (c₀)) (p : (c₀) ⟶ V),
      V.IsIrreducible → i ≫ p = 𝟙 V →
      SectionThree.PositiveLanglandsImage D (IntegralComparison.restrict (outer) W b i p)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem ThroughGrouped.opposite {y : Fin r → ℝ}
    {he : ∀ X, (evals) X L.data L.χ} {f : M t d ⟶ M t u}
    (h : L.ThroughGrouped O I χ D y he f) :
    Nonempty (L.OppositeIntegral O I χ D y he f) := by
  refine ⟨⟨h.W,h.b,h.w,h.formula,?_⟩⟩
  intro X i p _ hip
  have e : (inner).map i ≫ (inner).map p = 𝟙 _ := by
    rw [← Functor.map_comp,hip,(inner).map_id]
  exact ⟨_,IntegralComparison.natural _ _ _ h.commutes _ _ e,
    fun hd hi ↦ h.long hd _ _ _ hi e⟩

#print axioms ThroughCommon.natural
#print axioms ThroughGrouped.opposite
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
