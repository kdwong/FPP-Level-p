import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExceptionalFamily
import AlgebraicFPP.PlaneMovingFirst
import AlgebraicFPP.PlaneInitialMultiplicity
import AlgebraicFPP.PlaneRelativeIntegrals

/-! The exceptional family with the initially prescribed simple module
in the dominant order supplied by ordinary induction. -/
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
    {ι : Type} [DecidableEq ι] [Fintype ι] {s : ι → Spaces (rank α β)}
    (Hroot : OnRelativeRoots s (SignedOrder.line x (moving C.degree x h)) B ev)

local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving C.degree x h
local notation "par" => SignedOrder.line x (I₀)


variable [MeasurableSpace K.K] [BorelSpace K.K]

theorem family_from_standard_order (pr : Parameters C v x) (exceptional : Exceptional (contents α β 0 1) v h)
    (hj : Selected C x h j) (hi : Inner P)
    (H : BlockOrders x (I₀) a b)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hfin : ∀ d, FiniteTypeMultiplicities (M origin d).coaction)
    (hw : CompactWallRestrictions C.degree j ((R.coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ)
      (fun d ↦ finite_at_compact_points K (M origin d) (hfin d) τ)).operators
        (e := par) B Hroot.forward))
    (hl : D.IsLowest (M origin a).coaction μ)
    (Y : HC.{0} ρ.pair) (hy : Simple Y)
    (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hs : ∃ d, Dominant (par origin) d ∧
      IsSubquotient (ABPTV.inCoordinates ρ Y) (M origin d))
    (hf : SelectedPlaneFamilies K C.degree (I₀) j (fun t ↦ M t a) μ τ)
    (N : TemperedStage (P := P) (fun t ↦ M t a) (fun t ↦ ev t a))
    (hn : N.N.MeetsCompact)
    (hstage : ∀ t d, ∀ hd : Dominant (par t) d, Sorts x (I₀) t d a →
      ∃ L : N.OtherOrder (M t d), ∀ (U : Representations.{0} N.M)
        (i : U ⟶ N.Z) (p : N.Z ⟶ U),
        U.IsIrreducible → i ≫ p = 𝟙 U →
        D.IsLowest (L.induction.obj U).coaction μ →
        L.Restricts i p (B.operator t d a (Hroot.forward t d a (hd.forward a))) ∧
        L.ByGrouping i D (par t) (B.operator t d (SignedOrder.opposite d)
          (Hroot.forward t _ _ (hd.forward _)))) :

    ∃ (J : Ray → HC.{0} ρ.pair)
      (L : PlaneFamily C x h j P K.complexPoints (fun t ↦ M t a)
        (fun t ↦ ABPTV.inCoordinates ρ (J t)) μ τ),
      J origin = Y ∧ ResidualSigns (P.pairCoordinatesConjugation L.family.real)
        (ABPTV.inCoordinates ρ Y) μ τ := by
  have pl := pr.planes exceptional
  have hm := SelectedPlaneFamilies.multiplicity K hf (hfin a) hl.1
    (fun i ↦ (pl.degrees i).1) hj.moves
  have hy' := (ABPTV.inCoordinates_simple ρ Y).mp hy
  have hY := subquotient_moving_first K B Hroot.forward pl H (hE origin) hl _
    hy' ho hs hm N hn hstage
  obtain ⟨J,F,hJ,T⟩ := hf Y hy hY ho
  obtain ⟨L,hL,hres⟩ := family_of_grouping K R B Hroot.forward pr exceptional hj hi H
    hE hfin Hroot.fixed hw hl F T N hn hstage
  exact ⟨J,L,hJ,by rw [hL,← hJ]; exact hres⟩

#print axioms family_from_standard_order
end SignedOrder
end ClassicalFPP.SectionSeven
