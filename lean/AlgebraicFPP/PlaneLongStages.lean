import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveStages
import AlgebraicFPP.PlaneNaturalStages
import AlgebraicFPP.PlaneStagedNaturality

/-! Comparison with the long operator after grouping the positive exponents. -/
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

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
/-- A natural identity on the full coefficient implies the identity
on each direct summand. An isomorphism is allowed on the target,
including a comparison on the zero block. -/
theorem restrict_in_stages (hip : i ≫ p = 𝟙 U)
    (he : ∀ X, (evals) X L.data L.χ)
    (W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    (b : (outer).obj (c₀) ⟶ W.obj (c₀))
    (b' : (outer).obj (c₁) ⟶ W.obj (c₁))
    (hi : (outer).map ((inner).map i) ≫ b = b' ≫ W.map ((inner).map i))
    (w : W.obj (c₀) ≅ M t u)
    (f : M t d ⟶ M t u)
    (h : f = L.e.hom ≫ (Classical.choose (he N.Z)).hom ≫ b ≫ w.hom)
    : ∃ (e : L.induction.obj U ≅ (outer).obj (c₁)) (inc : W.obj (c₁) ⟶ M t u),
      Function.Injective (linearMap inc) ∧ L.incl i ≫ f = e.hom ≫ b' ≫ inc := by
  let e := Classical.choose (he U)
  let e₀ := Classical.choose (he N.Z)
  have nat : e.hom ≫ (outer).map ((inner).map i) = L.induction.map i ≫ e₀.hom :=
    O.staged_naturality I P.preservesBracket pQ.preservesBracket χ (zeroTwist I)
      U L.data L.χ i e e₀ (Classical.choose_spec (he U)) (Classical.choose_spec (he N.Z))
  let inc : W.obj (c₁) ⟶ M t u := W.map ((inner).map i) ≫ w.hom
  have inv : inc ≫ w.inv ≫ W.map ((inner).map p) = 𝟙 _ := by
    unfold inc
    rw [Category.assoc,Iso.hom_inv_id_assoc,← W.map_comp,← Functor.map_comp,hip,
      (inner).map_id,W.map_id]
  have inj : Function.Injective (linearMap inc) :=
    Function.LeftInverse.injective (g := linearMap (w.inv ≫ W.map ((inner).map p))) (fun v ↦
      LinearMap.congr_fun (congrArg linearMap inv) v)
  have formula : L.incl i ≫ f = e.hom ≫ b' ≫ inc := by
    rw [h]
    change (L.induction.map i ≫ L.e.inv) ≫ L.e.hom ≫ e₀.hom ≫ b ≫ w.hom =
      e.hom ≫ b' ≫ W.map ((inner).map i) ≫ w.hom
    rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,← nat,Category.assoc,
      ← Category.assoc ((outer).map _),hi,Category.assoc]
  exact ⟨e,inc,inj,formula⟩

#print axioms restrict_in_stages

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
/-- A natural identity on the full coefficient implies the identity
on each direct summand. An isomorphism is allowed on the target,
including a comparison on the zero block. -/
theorem positive_stages (hip : i ≫ p = 𝟙 U)
    (hχ : χ.value.val = 1)
    (he : ∀ X, (evals) X L.data L.χ)
    (W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    (b : (outer).obj (c₀) ⟶ W.obj (c₀))
    (b' : (outer).obj (c₁) ⟶ W.obj (c₁))
    (hi : (outer).map ((inner).map i) ≫ b = b' ≫ W.map ((inner).map i))
    (w : W.obj (c₀) ≅ M t u)
    (f : M t d ⟶ M t u)
    (h : f = L.e.hom ≫ (Classical.choose (he N.Z)).hom ≫ b ≫ w.hom)
    (G : ParityTensor.Grouping U (c₁))
    (hs : ParityTensor.Full G.small.T G.small.d)
    (hl : ParityTensor.Full G.large.T G.large.d)
    {y : Fin r → ℝ}
    (hp : StrictAfterGrouping y d → (c₁).IsIrreducible → PositiveImage.Retains D b') :
    L.ByGrouping i D y f := by
  obtain ⟨e,inc,inj,formula⟩ := L.restrict_in_stages i p O I χ hip he W b b' hi w f h
  exact ⟨{ B := B, n := n, Q := Q, Z := (c₁), comparison := G, F := O, χ := χ, trivial := hχ, e := e, W := W.obj (c₁), b := b', inc := inc, injective := inj, formula := formula },hs,hl,hp⟩

#print axioms positive_stages
end TemperedStage.OtherOrder
end ClassicalFPP.SectionSeven
