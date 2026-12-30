import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenResidualWeights

/-! The compact weights of the inducing representations after
removing the exterior determinant shift. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin a) (Fin 1) (Fin b)
local notation "color" => orthogonalRowColor (Fin 0) (Fin a) (Fin 1) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {α : Weight a} {β : Weight b} {lam : Dual ℂ D.h}

/-- The exceptional bottom-layer weight on the retained Levi.
Every retained coordinate has zero shift. The two terminal rows
are exactly the degree row minus a half and the spin row. -/
theorem exceptional_residual_weight (U : Cut α β)
    (Z : ABPTV.CorrespondingLeviDatum C X (spinRows (e₀) α β) lam)
    (hg : ∀ i : Fin a ⊕ Fin b, Retained α β (.inl i) → ((e₀) i C.compactGrading).re = 0) :
    (∀ i : Fin a ⊕ Fin b, Retained α β (.inl i) → (e₀).repr C.noncompactShift i = 0) ∧
    (∀ i, (e₀).repr Z.lowestWeight (.inl (tailIndex U.size i)) = (U.degree i : ℂ) - 1/2) ∧
    ∀ j : Fin b, b - zeroLength β ≤ j.val → (e₀).repr Z.lowestWeight (.inr j) = 1/2 := by
  refine ⟨fun i hi ↦ exterior_shift_coordinate (Fin 0) (Fin a) (Fin 1) (Fin b)
    P D hθ hD Q C i (hg i hi),fun i ↦ ?_,fun j hj ↦ ?_⟩
  · have hz := hg _ ((U.retained_even _).mpr (show a - rank α β ≤ (tailIndex U.size i).val
        from Nat.le_add_right _ _))
    rw [residual_coordinate P hθ D hD C Z _ hz,Cut.degree,Sum.elim_inl]
    push_cast
    ring
  have hh := (U.retained_odd_tail j).mpr hj
  rw [residual_coordinate P hθ D hD C Z _ (hg _ hh),Sum.elim_inr,(U.retained_odd j).mp hh]
  simp

end ClassicalFPP.SectionSeven
