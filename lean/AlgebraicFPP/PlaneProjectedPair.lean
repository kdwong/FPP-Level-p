import AlgebraicFPP.OrientedFullCartan
import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeCorrespondent
import AlgebraicFPP.PlaneRestrictedModule
import AlgebraicFPP.PlaneChosenFactor
import AlgebraicFPP.PlaneNormalizedContents
import AlgebraicFPP.PlaneCayleyParameter

/-! Restriction of the compact projection and of the corresponding real
infinitesimal character to an even by odd orthogonal ideal. -/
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
inductive ProjectedPair : {r t : ℕ} → PlaneSigns r t 0 1 →
    RestrictedModule (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin t)) →
    (Fin r ⊕ Fin t → ℝ) → (Fin r ⊕ Fin t → ℝ) → Prop where
  | whole {a b : ℕ}
      {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
      [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
      (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
      {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)
      {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
      (h23 : ABPTV.Theorem23Statement P)
      (s : PlaneSigns a b 0 1) (u : Fin a ⊕ Fin b → ℝ)
      (ha : I.lambdaA = realCoordinateWeightMap (s.basis
        (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD)) u)
      (hr : C.fineParameter I h23 ∈ Q.C.rootSystem.rootSpan ℝ) :
      ProjectedPair s (RestrictedModule.along (ABPTV.inCoordinates ρP X) id) u
        (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
          (Fin 0) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD)).repr (C.fineParameter I h23) (.inl i)).re)
  | summand {a b : ℕ}
      {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
      [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
      (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
      (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
      {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)
      {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
      (h23 : ABPTV.Theorem23Statement P)
      (hrel : C.IsRelativeCorrespondent I h23)
      (s : PlaneSigns a b 0 1) (u : Fin a ⊕ Fin b → ℝ)
      (ha : I.lambdaA = realCoordinateWeightMap (s.basis
        (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD)) u)
      (hreal : C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ)
      {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
      (e : (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin t)) ≃ₗ⁅ℂ⁆
        block (signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)) (Set.range (tailAxes (ε := 0) (δ := 1) hr ht)) Q.grading.val)
      (L : ((ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin t)) ×
        block (signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)) (Set.range (tailAxes (ε := 0) (δ := 1) hr ht))ᶜ Q.grading.val) ≃ₗ⁅ℂ⁆ Q.l)
      (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
      (hM : ∀ x, ((signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)) (e x).val).val.submatrix (tailAxes (ε := 0) (δ := 1) hr ht)
        (tailAxes (ε := 0) (δ := 1) hr ht) = ((signaturePairedComplexificationEquiv (Fin 0) (Fin r) (Fin 1) (Fin t)) x).val) :
      ProjectedPair (s.tail hr ht)
        (RestrictedModule.along (I.selectedLevi h23).inducing (fun x ↦ L (x,0)))
        (fun i ↦ u (tailSlots hr ht i))
        (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
          (Fin 0) (Fin a) (Fin 1) (Fin b) P hθ D Q C hD)).repr
            (C.fineParameter I h23) (.inl (tailSlots hr ht i))).re)

end ClassicalFPP.SectionSeven
