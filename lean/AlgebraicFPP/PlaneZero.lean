import AlgebraicFPP.PlaneCartan
import ClassicalFPP.SectionSixOriginalFullRoots
import ClassicalFPP.SectionSixOddZero

/-! In even signature, the central character of a single plane reversal
can be fixed only on a coordinate hyperplane. -/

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

variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "b₀" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "b₁" => signatureOriginalFullCartanBasis E I F K P hθ D Q C hD
local notation "e₁" => signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD
local notation "f₁" => planeFlip E I F K

variable [IsEmpty E] [IsEmpty F]

theorem planeFlip_zero (p : I ⊕ K) (hh : Q.C.h.map ((f₁) p).toLieHom = Q.C.h)
    (x : Dual ℂ Q.C.h)
    (ht : Q.C.centralCharacter
        (x.comp (((f₁) p).ofSubalgebras Q.C.h Q.C.h hh).toLinearEquiv.toLinearMap) =
      Q.C.centralCharacter x) :
    ∃ i, (e₁).repr x i = 0 := by
  obtain ⟨w,hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp ht
  have hroots := signature_nonOdd_full_root_range_fullBasis E I F K P hθ D Q C hD
  apply odd_sign_zero Q.C.rootSystem (e₁) hroots x (.inl p) w
  rw [← hw]
  exact planeFlip_pullback E I F K P hθ D Q C hD p hh x

end ClassicalFPP.OrthogonalReflection
