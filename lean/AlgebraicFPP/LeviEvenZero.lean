import AlgebraicFPP.LeviPlaneCharacter
import AlgebraicFPP.PlaneShiftZero
import AlgebraicFPP.SupportedCartan
import AlgebraicFPP.ActualRotation
import AlgebraicFPP.LargerZeroRow
import AlgebraicFPP.IntermediateType

/-! The required zero for the fine inducing parameter on the
original even orthogonal algebra. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K

open Langlands.HarishChandra

variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "q" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "b₀" => Basis.ofEquivFun (q)
local notation "e₀" => signatureChosenCompactDualBasis E I F K P D hθ hD
local notation "e₁" => signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD
local notation "f₁" => planeFlip E I F K
local notation "d" => signatureMatrices E I F K

variable [IsEmpty E] [IsEmpty F]

theorem levi_even_zero
    (σ : ℝ) (t : I ⊕ K → ℝ)
    (hl : Larger σ (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)))
    (ht : ∀ p, ((e₀) p C.compactGrading).re = t p)
    {X : HC.{0} ρP.pair} (Z : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (hz : ∀ p, σ * planeSign p = 1 → t p = 0 → (e₀).repr Z.weight p = 0) :
    ∃ i, (e₁).repr (C.fineParameter Z h23) i = 0 ∧ (e₁).repr Q.rhoU i = 0 := by
  let a := fun i ↦ t (.inl i)
  let b := fun k ↦ t (.inr k)
  have hg := actual_rotation E I F K P hθ D Q C hD t ht
  obtain ⟨J,M,_,_,_,_,A,i,p,hform,hT,hd,hi⟩ := zero_frame E I F K σ a b hl
  have hD' := Larger.form E I F K σ a b hl A hform
  have hf := planeFlip_grading E I F K Q a b hg A i p hi hT
  let R := Z.selectedLevi h23
  have hw : ∀ H : D.h, A.Supported ((d) H.val.val) → R.lowestWeight H = 0 := by
    apply weight_zero E I F K P hθ D hD A σ a b hform hT R.lowestWeight
    intro j hj ht'
    have he : C.noncompactShift ((b₀) j) = 0 :=
      shift_zero_plane E I F K P hθ D hD a b Q C hg j ht'
    have htj : t j = 0 := by cases j <;> exact ht'
    have hw' : Z.weight ((b₀) j) = 0 := by
      simpa only [signatureChosenCompactDualBasis,Basis.dualBasis_repr] using hz j hj htj
    rw [R.weight_shift,LinearMap.add_apply,he,add_zero] at hw'
    exact hw'
  obtain ⟨Y,_,hirr,ho,hY,_⟩ := C.intermediate_with_type Z h23
  letI : Nontrivial Y.V := hirr.1
  obtain ⟨_,_,hχ⟩ := id hY
  have hfix := levi_plane_character E I F K hθ C A hD' hd i p hi a b hg hT
    Y R.lowestType ho R.lowestWeight R.lowest.2.1 hw _ hχ hf
  exact planeShift_zero E I F K P hθ D Q C hD p hf Y _ hY _ hχ hfix

end ClassicalFPP.OrthogonalReflection
