import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSelectedOrder

/-! The long operators in the exceptional mixed-parity deformation.
The projection is chosen once, before sorting the real parameters.
A simultaneous collision requires no choice of a limiting direction. -/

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

/-- A change of order used in the comparison. Crossing a wall of
equal exponents is unnecessary since both orders use the same
refinement there. -/
def Sorts (x : Fin r → ℝ) (I : Finset (Fin r)) (t : Ray) (d a : Grade r) :=
  Respects (fun p q ↦ ω (slope I) q < ω (slope I) p ∧
    ω (SignedOrder.line x I t) p < ω (SignedOrder.line x I t) q) d a

/-- The ordinary positive image is needed only for one simple
summand of the induction at the fixed zero exponents. Its compact
projection is constant in the block order. -/
theorem deformation_of_stages (pl : Planes m l x h) (hj : FirstDegree l x h j)
    (H : BlockOrders x (I₀) a b)
    (hE : ∀ t, SectionFive.CompactEvaluationDetermines (M t a) (ev t a))
    (hfin : ∀ d, FiniteTypeMultiplicities (M origin d).coaction)
    (hcross : B.CompactInvariantOfCrossedParameters (fun d ↦ ω d.val)
      (fun t ↦ ω (par t)) ev)
    (hw : PlaneComparisons l j (I₀) ((R.coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ)
      (fun d ↦ finite_at_compact_points K (M origin d) (hfin d) τ)).operators
        (e := par) B reg))
    (hl : D.IsLowest (M origin a).coaction μ)
    (hs : ∀ t, (J t).IsIrreducible ∧ IsSubquotient (J t) (M t a) ∧ μ.Occurs (J t).coaction)
    (hm : ∀ t, letI := μ.action; letI := (M t a).coaction
          finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) (M t a).V) = 1)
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
    Nonempty (Intertwiners x (I₀) (typeAt K.complexPoints τ) (fun t ↦ compactAt K.complexPoints (J t))
      (PlaneFactor l x h j) (Inversion l x h j)) := by
  obtain ⟨U,i,p,hu,hip,hμ⟩ := N.select (hE origin) hl
  let hf := fun d ↦ finite_at_compact_points K (M origin d) (hfin d) τ
  let C := R.coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) hf
  let T := C.operators (e := par) B reg
  have hconst : ConstantCrossings T :=
    R.constant_crossings (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) hf B reg hcross
  let π := compactMultiplicityMap K.complexPoints (typeAt K.complexPoints τ) (N.induce (p ≫ i) origin)
  have hπ (t) : C.transition (N.induce (p ≫ i) t) = π :=
    R.transition_origin (κ := K.complexPoints) (δ := typeAt K.complexPoints τ) hf t a a _ _
      (N.stationary hE (p ≫ i) t (R.j t a) (R.preserves t a))
  apply BlockOrders.plane_intertwiners pl hj T H hw hconst _ π
  intro t d hd hsort
  obtain ⟨L,hL⟩ := hstage t d hd hsort
  obtain ⟨hr,hpos⟩ := hL U i p hu hip (L.lowest hn hμ)
  obtain ⟨hirr,hsub,ho⟩ := hs t
  let z := SignedOrder.opposite d
  have e := L.selected i p K C hn hip hμ hirr hsub ho (hm t)
    (B.operator t d a (reg t d a (hd.forward a)))
    (B.operator t a z (reg t a z (hd.opposite_forward a)))
    (B.operator t d z (reg t d z (hd.forward z)))
    (B.cocycle t d a z _ _ _) hr hpos
  rw [hπ] at e
  exact e

#print axioms deformation_of_stages
end SignedOrder
end ClassicalFPP.SectionSeven
