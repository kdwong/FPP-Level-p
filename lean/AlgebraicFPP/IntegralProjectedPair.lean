import AlgebraicFPP.OrientedFullCartan
import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralContents
import ClassicalFPP.SectionSixRetainedCoordinates
import AlgebraicFPP.PlaneRelativeCorrespondent
import AlgebraicFPP.PlaneRestrictedModule
import AlgebraicFPP.PlaneChosenFactor
import AlgebraicFPP.PlaneNormalizedContents
import AlgebraicFPP.PlaneCayleyParameter

/-! Restriction of the two parameters of the lowest-type correspondence.
The extra Cartan direction in odd by odd signature is retained. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing


open SectionFour SectionSix
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor


/-- The two Cartan parameters of the SR–V correspondence, with a
distinguished orthogonal ideal. In the Levi case the restriction of
the outer half-sum to this semisimple ideal is zero. -/
inductive IntegralProjectedPair {ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] : {r t : ℕ} → PlaneSigns r t ε δ →
    RestrictedModule (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)) →
    (Fin r ⊕ Fin t → ℝ) → (FullIndex r t ε δ → ℝ) → Prop where
  | zero {a b : ℕ}
      {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
      [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
      (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
      {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
      {X : HC.{0} ρP.pair}
      (s : PlaneSigns a b ε δ) (μ : CompactType A₀)
      (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
      (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
      (w : Dual ℂ D.h) (hw : D.IsHighestWeight μ w)
      (hp : C.IsLambdaA w 0)
      (Λ : Q.C.DominantRealParameter)
      (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
      IntegralProjectedPair s (RestrictedModule.along (ABPTV.inCoordinates ρP X) id) 0
        (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
          (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)).repr Λ.val.val i).re)
  | whole {a b : ℕ}
      {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
      [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
      (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
      {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
      {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
      (h23 : ABPTV.Theorem23Statement P)
      (s : PlaneSigns a b ε δ) (u : Fin a ⊕ Fin b → ℝ)
      (ha : I.lambdaA = realCoordinateWeightMap (s.basis
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)) u)
      (hr : C.fineParameter I h23 ∈ Q.C.rootSystem.rootSpan ℝ) :
      IntegralProjectedPair s (RestrictedModule.along (ABPTV.inCoordinates ρP X) id) u
        (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
          (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)).repr (C.fineParameter I h23) i).re)
  | summand {a b : ℕ}
      {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
      [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
      (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
      (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
      {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
      {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
      (h23 : ABPTV.Theorem23Statement P)
      (hrel : C.IsRelativeCorrespondent I h23)
      (s : PlaneSigns a b ε δ) (u : Fin a ⊕ Fin b → ℝ)
      (ha : I.lambdaA = realCoordinateWeightMap (s.basis
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)) u)
      (hreal : C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ)
      {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
      (e : (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)) ≃ₗ⁅ℂ⁆
        block (signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)) (Set.range (tailAxes (ε := ε) (δ := δ) hr ht)) Q.grading.val)
      (L : ((ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)) ×
        block (signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)) (Set.range (tailAxes (ε := ε) (δ := δ) hr ht))ᶜ Q.grading.val) ≃ₗ⁅ℂ⁆ Q.l)
      (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
      (hM : ∀ x, ((signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)) (e x).val).val.submatrix (tailAxes (ε := ε) (δ := δ) hr ht)
        (tailAxes (ε := ε) (δ := δ) hr ht) = ((signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)) x).val) :
      IntegralProjectedPair (s.tail hr ht)
        (RestrictedModule.along (I.selectedLevi h23).inducing (fun x ↦ L (x,0)))
        (fun i ↦ u (tailSlots hr ht i))
        (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
          (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)).repr
            (C.fineParameter I h23) (tailCoordinates hr ht i)).re)

end ClassicalFPP.SectionSeven
