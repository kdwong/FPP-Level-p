import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneChosenCharacter
import AlgebraicFPP.PlaneParameterOrder

/-! The parameter of the prescribed tail factor in the mixed case of Lemma 7.3. -/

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

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)))

open SectionSeven
variable {α : Weight a} {β : Weight b} (R : Cut α β)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))
open SectionSeven

open SectionEight
variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P₁)

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)


local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD

variable {B₁ : Type} [CommRing B₁] [HopfAlgebra ℂ B₁]
  (Q₁ : ProperThetaStableParabolic P₁ B₁)
  (C₁ : BottomLayerCartan D₁ Q₁)

local notation "c₁" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
  P₁ hθ₁ D₁ Q₁ C₁ hD₁

open CategoryTheory

theorem ChosenSpinFactor.realizes
    (s : PlaneSigns a b 0 1) (ξ : Dual ℂ Q.C.h)
    {γ : PairConjugation P₁.pairCoordinates} {J : Representations.{0} P₁.pairCoordinates}
    (sel : ChosenSpinFactor P Q R.size (SectionFive.zeroLength_le β) α β s (ξ - Q.rhoU) γ J)
    {x : Fin (rank α β) → ℝ}
    (pr : Parameters R (fun i ↦ ((s.fullBasis (c₀)).repr ξ i).re) x) :
    ∃ η : Dual ℂ Q₁.C.h,
      HasInfinitesimalCharacter J.action (Q₁.C.centralCharacter η) ∧
      R.Realizes x (fun i ↦ (((s.tail R.size (SectionFive.zeroLength_le β)).fullBasis (c₁)).repr η (.inl i)).re) := by
  obtain ⟨η,hχ,ht⟩ := ChosenSpinFactor.parameter P R.size (SectionFive.zeroLength_le β) P₁
    hθ D hD hθ₁ D₁ hD₁ C Q₁ C₁ s ξ sel
  exact ⟨η,hχ,pr.realizes (fun i ↦ congrArg Complex.re (ht i))⟩

#print axioms ChosenSpinFactor.realizes
end ClassicalFPP.SectionSix
