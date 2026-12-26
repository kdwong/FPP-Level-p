import ClassicalFPP.SectionSixProductCartan
import ClassicalFPP.SectionFiveLeviFactors
import ClassicalFPP.SectionSevenHighestComparison
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.RealPointHermitianPairForm

/-! The retained orthogonal factor of the selected module. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open ClassicalFPP.SectionFive

open private ClassicalFPP.SectionFive.product_positions from ClassicalFPP.SectionFiveLeviFactors

variable {A₀ g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {X : HarishChandraAction P V} {μ : CompactType A₀} {η : Dual ℂ D.h} {h23 : Theorem23Statement P}

/-- Either the retained module is the original module, or it is the
orthogonal factor of the selected Levi module. In the latter case the
fixed exterior highest vector has weight equal to the complementary
part of the selected lowest weight. -/
inductive RetainedFactor (D : CompactWeightData P) (X : HarishChandraAction P V)
    (μ : CompactType A₀) (η : Dual ℂ D.h) (h23 : Theorem23Statement P) :
    ∀ {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
      [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P' : CartanPair A g}
      (D' : CompactWeightData P'), (D.h →ₗ[ℂ] D'.h) → Dual ℂ D'.h →
        P'.AdjointDefinedOverReal → GKModule.{0} P'.pairCoordinates → Prop where
  | whole {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
      (C : BottomLayerCartan D Q) (hP : P.AdjointDefinedOverReal)
      (J : GKModule.{0} P.pairCoordinates) (E : J.V ≃ₗ[ℂ] V)
      (he : J.Intertwines X.toGKModule E.toLinearMap) :
      RetainedFactor D X μ η h23 D LinearMap.id η hP J
  | product {A g B A₂ l₂ : Type}
      [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
      [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P' : CartanPair A g}
      [CommRing B] [HopfAlgebra ℂ B] [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing l₂] [LieAlgebra ℂ l₂] {R₂ : PairCoordinates (ℂ ⊗[ℝ] A₂) l₂}
      {γ₂ : PairConjugation R₂} {W : GKModule.{0} R₂}
      {Q : ProperThetaStableParabolic P B} {C : BottomLayerCartan D Q}
      {D' : CompactWeightData P'} {r : D.h →ₗ[ℂ] D'.h} {η' : Dual ℂ D'.h}
      {hP : P'.AdjointDefinedOverReal} {J : GKModule.{0} P'.pairCoordinates}
      (I : BottomLayerInput C X) (hμ : I.lowestType = μ) (hη : I.weight = η)
      (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
        (P'.pairCoordinatesConjugation hP) γ₂ (I.selectedLevi h23).inducing J W)
      (real : CompactRealization γ₂) (irr : W.IsIrreducible) (σ : CompactType A₂)
      (S : ProductCartan C D' L.coordinates r σ
        ((I.selectedLevi h23).lowestWeight - η'.comp r)) :
      RetainedFactor D X μ η h23 D' r η' hP J

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P' : CartanPair A g} {D' : CompactWeightData P'}
  {r : D.h →ₗ[ℂ] D'.h} {η' : Dual ℂ D'.h} {hP : P'.AdjointDefinedOverReal}
  {J : GKModule.{0} P'.pairCoordinates} {U : CompactType A}

/-- The same embedding of the retained factor applies to all compact
constituents. The shift is the pullback of the weight difference. -/
theorem RetainedFactor.positions (F : RetainedFactor D X μ η h23 D' r η' hP J)
    (low : D.IsLowest X.compactAction μ) (hw : D.IsHighestWeight μ η)
    (hU : D'.IsHighestWeight U η')
    (pts : CompactRealization (P'.pairCoordinatesConjugation hP))
    (sep : SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k) :
    U.Occurs J.coaction ∧ ∀ (τ : CompactType A) (ν : Dual ℂ D'.h),
      D'.IsHighestWeight τ ν → ResidualPosition D X μ η ((ν - η').comp r)
        h23 (P'.pairCoordinatesConjugation hP) J U τ := by
  cases F with
  | whole C hP J E he =>
    let e := GKModule.isoOfLinearEquiv (X := J) (Y := X.toGKModule) E he
    have hf (τ : CompactType A₀) (x : J.V) (hx : x ∈ τ.isotypic J.coaction) :
        E x ∈ τ.isotypic X.compactAction :=
      leviType_isotypic_map_le e.hom ⟨τ.dim, τ.action, τ.simple⟩ ⟨x, hx, rfl⟩
    constructor
    · let _ := μ.isotypic_nontrivial_of_occurs X.compactAction low.1
      obtain ⟨⟨v, hv⟩, hn⟩ := exists_ne (0 : μ.isotypic X.compactAction)
      have hu : v ∈ U.isotypic X.compactAction :=
        SectionSeven.same_highest_isotypic C hw hU X.compactAction hv
      exact (leviType_occurs_pairIso_iff e ⟨U.dim, U.action, U.simple⟩).mpr
        (leviType_occurs_of_mem_isotypic ⟨U.dim, U.action, U.simple⟩ X.compactAction
          hu (fun hz ↦ hn (Subtype.ext hz)))
    intro τ ν ht
    refine .whole E (fun H ↦ ⟨(H.toPairForm X hP sep).pullback e.hom, fun _ _ ↦ rfl⟩)
      (fun x hx ↦ SectionSeven.same_highest_isotypic C hU hw X.compactAction (hf U x hx)) ?_
    intro θ hθ x hx
    have heq : η + (ν - η).comp LinearMap.id = ν := by
      rw [LinearMap.comp_id]
      abel
    rw [heq] at hθ
    exact SectionSeven.same_highest_isotypic C ht hθ X.compactAction (hf τ x hx)
  | product I hμ hη L real irr σ S =>
    have hbase := S.tensor_highest hU
    rw [add_comm (η'.comp r), sub_add_cancel] at hbase
    obtain ⟨ho, h⟩ := ClassicalFPP.SectionFive.product_positions I hμ hη L pts real irr U σ hbase
    refine ⟨ho, fun τ ν ht ↦ h τ _ fun T hT ↦ ?_⟩
    have hw := S.tensor_highest ht T hT
    convert hw using 1
    ext H
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    abel

end ClassicalFPP.SectionSix
