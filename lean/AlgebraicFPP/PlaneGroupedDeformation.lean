import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMultiplicity
import AlgebraicFPP.PlanePositiveStages

/-! The ordered operators for the exceptional part of §7.3. We derive
multiplicity one, the projection, and simplicity after grouping before
applying the positive image theorem. -/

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


namespace SignedOrder
variable {r m : ℕ} {x : Fin r → ℝ} {h : ℝ} {l : Fin r → ℕ} {j : Fin r}
    {a b : Grade r} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {ev : ∀ s u, (M s u).V →ₗ[ℂ] E}
    {J : Ray → Representations.{0} P.pairCoordinates}
    (K : ABPTV.CompactRealization A)
    (R : CompactIdentifications (S := M) ev)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t d u, Forward (SignedOrder.line x (moving l x h) t) d u → B.regular t d u)

local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)


variable [MeasurableSpace K.K] [BorelSpace K.K]

theorem grouped_deformation (pl : Planes m l x h) (hj : FirstDegree l x h j)
    (H : BlockOrders x (I₀) a b)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hfin : ∀ d, FiniteTypeMultiplicities (M origin d).coaction)
    (hcross : B.CompactInvariantOfCrossedParameters (fun d ↦ ω d.val)
      (fun t ↦ ω (par t)) ev)
    (hw : PlaneComparisons l j (I₀) ((R.coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ)
      (fun d ↦ finite_at_compact_points K (M origin d) (hfin d) τ)).operators
        (e := par) B reg))
    (hl : D.IsLowest (M origin a).coaction μ)
    (hj₀ : j ∈ moving l x h)
    (F : Family P K.complexPoints (fun t ↦ M t a) J μ)
    (test : PlaneTest l (moving l x h) j (restriction F.action)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ))
    (N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a))
    (hn : N.N.MeetsCompact)
    (hstage : ∀ t d, ∀ hd : Dominant (par t) d, Sorts x (I₀) t d a →
      ∃ L : N.OtherOrder (M t d), ∀ (U : Representations.{0} N.M)
        (i : U ⟶ N.Z) (p : N.Z ⟶ U),
        U.IsIrreducible → i ≫ p = 𝟙 U →
        D.IsLowest (L.induction.obj U).coaction μ →
        L.Restricts i p (B.operator t d a (reg t d a (hd.forward a))) ∧
        L.ByGrouping i D (par t) (B.operator t d (SignedOrder.opposite d)
          (reg t _ _ (hd.forward _)))) :
    Nonempty (Intertwiners x (I₀) (typeAt K.complexPoints τ) (fun t ↦ compactAt K.complexPoints (J t))
      (PlaneFactor l x h j) (Inversion l x h j)) := by
  refine deformation_of_stages K R B reg pl hj H hE hfin hcross hw hl
    (fun t ↦ ⟨F.irreducible t,F.subquotient t,F.lowest t⟩)
    (plane_multiplicity K R pl hj₀ F test) N hn ?_
  intro t d hd hsort
  obtain ⟨L,hL⟩ := hstage t d hd hsort
  refine ⟨L,?_⟩
  intro U i p hu hip hμ
  obtain ⟨hr,hg⟩ := hL U i p hu hip hμ
  exact ⟨hr,L.positive_of_grouping i (line_nonneg pl t) hd hu hg⟩

#print axioms grouped_deformation
end SignedOrder
end ClassicalFPP.SectionSeven
