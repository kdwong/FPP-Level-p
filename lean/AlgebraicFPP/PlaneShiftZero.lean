import AlgebraicFPP.PlaneZero
import AlgebraicFPP.ShiftedReflection
import AlgebraicFPP.RadicalCoordinate

/-! A zero coordinate common to the inducing parameter and the shift. -/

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

open Langlands.HarishChandra UniversalEnvelopingAlgebra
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

variable [IsEmpty E] [IsEmpty F] [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  (p : I ⊕ K) (hg : (planeFlip E I F K) p Q.grading.val = Q.grading.val)

/-- The zero can be chosen in the part on which the nilradical
half-sum vanishes. -/
theorem planeShift_zero
    (Y : Representations.{0} Q.leviPair) [Nontrivial Y.V] (x : Dual ℂ Q.C.h)
    (hY : Q.HasLeviInfinitesimalCharacter Y (x - Q.rhoU))
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter Y.action χ)
    (hf : χ.comp (envelopingCenterMapOfLieEquiv (Q.onLevi ((f₁) p) hg)) = χ) :
    ∃ i, (e₁).repr x i = 0 ∧ (e₁).repr Q.rhoU i = 0 := by
  have hh := planeFlip_normalizes E I F K P hθ D Q C hD p
  apply fixed_zero_coordinate (fun i ↦ (e₁).repr x i) (fun i ↦ (e₁).repr Q.rhoU i)
  intro n
  have h := Q.shifted_character_fixed ((f₁) p) hg hh Y _ hY χ hχ hf (1 + 2 * (n : ℂ))
  obtain ⟨i,hi⟩ := planeFlip_zero E I F K P hθ D Q C hD p hh _ h
  rw [add_smul,one_smul,← add_assoc,sub_add_cancel] at hi
  exact ⟨i, by simpa only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    using hi⟩

end ClassicalFPP.OrthogonalReflection
