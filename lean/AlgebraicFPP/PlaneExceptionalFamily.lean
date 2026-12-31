import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneSeries
import AlgebraicFPP.PlaneGroupedDeformation
import AlgebraicFPP.PlaneWallRestriction
import ClassicalFPP.SectionSevenNormal

/-! From the restriction formulas at the walls and the positive
standard integrals to the exceptional family of §7.3. -/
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
variable {n k : ℕ} {α : SectionSix.Weight n} {β : SectionSix.Weight k} {v : FullIndex n k 0 1 → ℝ}
    {C : Cut α β} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
    {a b : Grade (rank α β)} {M : Ray → Grade (rank α β) → Representations.{0} P.pairCoordinates}
    {ev : ∀ s u, (M s u).V →ₗ[ℂ] E}
    {J : Ray → Representations.{0} P.pairCoordinates}
    (K : ABPTV.CompactRealization A)
    (R : CompactIdentifications (S := M) ev)
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t d u, Forward (SignedOrder.line x (moving C.degree x h) t) d u → B.regular t d u)

local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)


variable [MeasurableSpace K.K] [BorelSpace K.K]

theorem family_of_grouping (pr : Parameters C v x) (exceptional : Exceptional (contents α β 0 1) v h)
    (hj : Selected C x h j) (hi : Inner P)
    (H : BlockOrders x (I₀) a b)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hfin : ∀ d, FiniteTypeMultiplicities (M origin d).coaction)
    (hcross : B.CompactInvariantOfCrossedParameters (fun d ↦ ω d.val)
      (fun t ↦ ω (par t)) ev)
    (hw : PlaneComparisons C.degree j (I₀) ((R.coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ)
      (fun d ↦ finite_at_compact_points K (M origin d) (hfin d) τ)).operators
        (e := par) B reg))
    (hl : D.IsLowest (M origin a).coaction μ)
    (F : Family P K.complexPoints (fun t ↦ M t a) J μ)
    (test : PlaneTest C.degree (moving C.degree x h) j (restriction F.action)
      (typeAt K.complexPoints μ) (typeAt K.complexPoints τ))
    (N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a))
    (hn : N.N.MeetsCompact)
    (hstage : ∀ t d, ∀ hd : Dominant (par t) d, Sorts x (I₀) t d a →
      ∃ L : N.OtherOrder (M t d), ∀ (U : Representations.{0} N.M)
        (i : U ⟶ N.Z) (p : N.Z ⟶ U),
        U.IsIrreducible → i ≫ p = 𝟙 U →
        D.IsLowest (L.induction.obj U).coaction μ →
        L.Restricts i p (B.operator t d a (reg t d a (hd.forward a))) ∧
        L.PositiveRestriction i D (B.operator t d (SignedOrder.opposite d)
          (reg t _ _ (hd.forward _)))) :
    ∃ L : PlaneFamily C x h j P K.complexPoints (fun t ↦ M t a) J μ τ,
      L.family = F ∧ ResidualSigns (P.pairCoordinatesConjugation F.real) (J origin) μ τ := by
  have pl := pr.planes exceptional
  obtain ⟨L⟩ := deformation_of_stages K R B reg pl hj.toFirstDegree H hE hfin hcross
    hw hl (fun t ↦ ⟨F.irreducible t,F.subquotient t,F.lowest t⟩)
    (plane_multiplicity K R pl hj.moves F test) N hn hstage
  exact ⟨⟨F,hi,test,L⟩,rfl,F.exceptional_deformation pl hj.toFirstDegree hj.moves hi test L⟩

#print axioms family_of_grouping
end SignedOrder
end ClassicalFPP.SectionSeven
