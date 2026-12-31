import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInitialOrder
import AlgebraicFPP.PlaneGroupedDeformation

/-! The initial standard module can be taken in any dominant order.
At a tie the two normalized comparisons are inverse to one another. -/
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


include B reg in
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
/-- Transport at a wall where both flags are standard. This is the only
step at which an inverse on an entire ordinary module is used. -/
theorem dominant_subquotient {Y : Representations.{0} P.pairCoordinates} {t : Ray}
    (ha : Dominant (par t) a) (hb : Dominant (par t) b)
    (hs : IsSubquotient Y (M t a)) : IsSubquotient Y (M t b) := by
  let f := B.operator t a b (reg t _ _ (ha.forward b))
  let g := B.operator t b a (reg t _ _ (hb.forward a))
  have e : f ≫ g = 𝟙 (M t a) :=
    (B.cocycle t a b a _ _ (B.diagonal t a)).symm.trans (B.identity t a)
  have hi : Function.Injective (linearMap f) :=
    Function.LeftInverse.injective (g := linearMap g)
      (fun v ↦ LinearMap.congr_fun (congrArg linearMap e) v)
  obtain ⟨T,j,q,hj,hq⟩ := hs
  exact ⟨T,j ≫ f,q,hi.comp hj,hq⟩

include B reg in
/-- A simple constituent of an initially ordered standard module is
a constituent of the fixed moving-first order when it contains the
prescribed type of multiplicity one. -/
theorem subquotient_moving_first (pl : Planes m l x h)
    (H : BlockOrders x (I₀) a b)
    (hE : SectionFive.CompactEvaluationDetermines (M origin a) (ev origin a))
    (hl : D.IsLowest (M origin a).coaction μ)
    (Y : Representations.{0} P.pairCoordinates) (hy : Y.IsIrreducible)
    (ho : μ.Occurs Y.coaction)
    (hs : ∃ d, Dominant (par origin) d ∧ IsSubquotient Y (M origin d))
    (hm : finrank ℂ ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints (M origin a))) = 1)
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

    IsSubquotient Y (M origin a) := by
  obtain ⟨d₀,hd₀,hY⟩ := hs
  obtain ⟨d,hd,hsort,_⟩ := H.at_parameter origin.val
  obtain ⟨L,hL⟩ := hstage origin d hd hsort
  obtain ⟨U,i,p,hU,hip,hμ⟩ := N.select hE hl
  have ho' := dominant_subquotient B reg hd₀ hd hY
  have hg := (hL U i p hU hip (L.lowest hn hμ)).2
  have hpos := L.positive_of_grouping i (line_nonneg pl origin) hd hU hg
  let z := SignedOrder.opposite d
  exact L.transfer_constituent i K hn hμ hy ho' ho hm _
    (B.operator origin d a (reg origin d a (hd.forward a)))
    (B.operator origin a z (reg origin a z (hd.opposite_forward a)))
    (B.cocycle origin d a z _ _ _) hpos

#print axioms subquotient_moving_first
end SignedOrder
end ClassicalFPP.SectionSeven
