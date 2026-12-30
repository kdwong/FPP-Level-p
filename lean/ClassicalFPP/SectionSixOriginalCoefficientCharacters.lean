import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOriginalInducingCoordinates
import ClassicalFPP.SectionFourInducingCoefficientComparison
import ClassicalFPP.SectionSixSignatureLevels

/-! The prescribed original positive-level coefficient coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

def orthogonalUnitaryTranslation (m n ε δ : ℕ) : ℕ := m + n - 1 + ε + δ

theorem orthogonalUnitaryTranslation_cast (m n ε δ : ℕ) (h : 0 < m + n) :
    (orthogonalUnitaryTranslation m n ε δ : ℂ) = (m : ℂ) + n - 1 + ε + δ := by
  have hs : ((m + n - 1 : ℕ) : ℂ) = ((m + n : ℕ) : ℂ) - 1 :=
    by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℂ) (show 1 ≤ m + n from h))
  simp only [orthogonalUnitaryTranslation, Nat.cast_add, hs]

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan E I F K) (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "plane" => signatureChosenCompactPlane E I F K P hθ D hD

def signatureUnitaryInducingCoordinate (μ : Module.Dual ℂ D.h)
    (a : I → ℝ) (b : K → ℝ) : I ⊕ K → ℂ
  | .inl i => μ (plane (.inl i)) + Fintype.card I - 1 + Fintype.card E -
      LinearMap.trace ℂ (unitaryPositiveNoncompactMatrices a b)
        (unitaryNilradicalCartanAction a b (Pi.single i 1) (fun _ ↦ 0))
  | .inr k => μ (plane (.inr k)) + Fintype.card K - 1 + Fintype.card F -
      LinearMap.trace ℂ (unitaryPositiveNoncompactMatrices a b)
        (unitaryNilradicalCartanAction a b (fun _ ↦ 0) (Pi.single k 1))

theorem signaturePositiveLevel_compact_rank_pos (a : I → ℝ) (b : K → ℝ)
    (v : RotationPositiveLevel (Sum.elim a b)) : 0 < Fintype.card I + Fintype.card K := by
  have hv := (Finset.mem_filter.mp v.property).1
  obtain ⟨p, _, _⟩ := Finset.mem_image.mp hv
  have hp : 0 < Fintype.card (I ⊕ K) := Fintype.card_pos_iff.mpr ⟨p⟩
  simpa only [Fintype.card_sum] using hp

variable (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {X : HC.{u} ρP.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
  (v : RotationPositiveLevel (Sum.elim a b))

local notation "J" => RotationLevelIndex (Sum.elim a b) v
local notation "shift" => (Fintype.card I : ℂ) + Fintype.card K - 1 + Fintype.card E + Fintype.card F
local notation "λhat" => signatureUnitaryInducingCoordinate E I F K P hθ D hD μ a b

include ha hb hgrading

theorem signaturePositiveLevel_inducing_coordinate_translation (p : J) :
    λhat p.val - Z.lowestWeight (plane p.val) = shift := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | inl i =>
    have hi : 0 < a i := by
      change a i = v.val at hp
      rw [hp]
      exact rotationPositiveLevel_pos _ v
    exact signature_prescribed_unitary_translation_first_plane E I F K Q C Z hθ a b hb hgrading i hi
      _ (signatureChosenCompactPlane_first_ambient E I F K P hθ D hD i)
  | inr k =>
    have hk : 0 < b k := by
      change b k = v.val at hp
      rw [hp]
      exact rotationPositiveLevel_pos _ v
    exact signature_prescribed_unitary_translation_second_plane E I F K Q C Z hθ a ha b hgrading k hk
      _ (signatureChosenCompactPlane_second_ambient E I F K P hθ D hD k)

end ClassicalFPP.SectionSix
