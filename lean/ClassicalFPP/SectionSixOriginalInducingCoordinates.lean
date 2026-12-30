import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOriginalUnitaryInducingComparison
import ClassicalFPP.SectionSixRealCompactCartan

/-! The prescribed inducing comparison in the original compact dual basis. -/

noncomputable section
open Langlands.HarishChandra
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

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

def signatureChosenCompactPlane (p : I ⊕ K) : D.h :=
  (signatureChosenCompactCartanEquiv E I F K P D hθ hD).symm (Pi.single p 1)

theorem signature_compact_dual_coordinate_evaluation (ν : Module.Dual ℂ D.h) (p : I ⊕ K) :
    (signatureChosenCompactDualBasis E I F K P D hθ hD).repr ν p =
      ν (signatureChosenCompactPlane E I F K P hθ D hD p) := by
  rw [signatureChosenCompactDualBasis, Basis.dualBasis_repr]
  simp only [Basis.coe_ofEquivFun, signatureChosenCompactPlane]

private theorem single_one_real_complex {J : Type*} [DecidableEq J] (p : J) :
    (fun j ↦ ((Pi.single p 1 : J → ℝ) j : ℂ)) = (Pi.single p 1 : J → ℂ) := by
  funext j
  by_cases h : p = j <;> simp [Pi.single_apply, h, eq_comm]

theorem signatureChosenCompactPlane_first_ambient (i : I) :
    (((signatureChosenCompactPlane E I F K P hθ D hD (.inl i)) : P.k) :
      ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (Pi.single i 1) (fun _ ↦ 0) := by
  have h := signature_compact_real_coordinates_ambient E I F K P hθ D hD
    (Pi.single (.inl i) 1)
  rw [single_one_real_complex] at h
  have hL : (fun j : I ↦ (Pi.single (.inl i) 1 : I ⊕ K → ℝ) (.inl j)) = Pi.single i 1 := by
    funext j
    by_cases hij : i = j <;> simp [Pi.single_apply, hij, eq_comm]
  have hR : (fun k : K ↦ (Pi.single (.inl i) 1 : I ⊕ K → ℝ) (.inr k)) = fun _ ↦ 0 := by
    funext k
    simp [Pi.single_apply]
  exact h.trans (congrArg₂ (fun (x : I → ℝ) (y : K → ℝ) ↦
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K x y) hL hR)

theorem signatureChosenCompactPlane_second_ambient (k : K) :
    (((signatureChosenCompactPlane E I F K P hθ D hD (.inr k)) : P.k) :
      ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun _ ↦ 0) (Pi.single k 1) := by
  have h := signature_compact_real_coordinates_ambient E I F K P hθ D hD
    (Pi.single (.inr k) 1)
  rw [single_one_real_complex] at h
  have hL : (fun i : I ↦ (Pi.single (.inr k) 1 : I ⊕ K → ℝ) (.inl i)) = fun _ ↦ 0 := by
    funext i
    simp [Pi.single_apply]
  have hR : (fun j : K ↦ (Pi.single (.inr k) 1 : I ⊕ K → ℝ) (.inr j)) = Pi.single k 1 := by
    funext j
    by_cases hkj : k = j <;> simp [Pi.single_apply, hkj, eq_comm]
  exact h.trans (congrArg₂ (fun (x : I → ℝ) (y : K → ℝ) ↦
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K x y) hL hR)

variable (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  {X : HC.{u} ρP.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

theorem signature_prescribed_lowest_first_coordinate
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) (i : I) (hi : 0 < a i) :
    (signatureChosenCompactDualBasis E I F K P D hθ hD).repr Z.lowestWeight (.inl i) =
      (signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ (.inl i) -
        ((Fintype.card F : ℂ) + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
          ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ)) := by
  simp only [signature_compact_dual_coordinate_evaluation]
  exact signature_prescribed_lowest_positive_first_plane E I F K Q C Z hθ a b hb hgrading i hi
    _ (signatureChosenCompactPlane_first_ambient E I F K P hθ D hD i)

theorem signature_prescribed_lowest_second_coordinate
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) (k : K) (hk : 0 < b k) :
    (signatureChosenCompactDualBasis E I F K P D hθ hD).repr Z.lowestWeight (.inr k) =
      (signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ (.inr k) -
        ((Fintype.card E : ℂ) + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
          ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ)) := by
  simp only [signature_compact_dual_coordinate_evaluation]
  exact signature_prescribed_lowest_positive_second_plane E I F K Q C Z hθ a ha b hgrading k hk
    _ (signatureChosenCompactPlane_second_ambient E I F K P hθ D hD k)

theorem signature_prescribed_unitary_translation_first_coordinate
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) (i : I) (hi : 0 < a i) :
    ((signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ (.inl i) +
      Fintype.card I - 1 + Fintype.card E - LinearMap.trace ℂ
        (unitaryPositiveNoncompactMatrices a b)
        (unitaryNilradicalCartanAction a b (Pi.single i 1) (fun _ ↦ 0))) -
      (signatureChosenCompactDualBasis E I F K P D hθ hD).repr Z.lowestWeight (.inl i) =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + Fintype.card E + Fintype.card F := by
  simp only [signature_compact_dual_coordinate_evaluation]
  exact signature_prescribed_unitary_translation_first_plane E I F K Q C Z hθ a b hb hgrading i hi
    _ (signatureChosenCompactPlane_first_ambient E I F K P hθ D hD i)

theorem signature_prescribed_unitary_translation_second_coordinate
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) (k : K) (hk : 0 < b k) :
    ((signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ (.inr k) +
      Fintype.card K - 1 + Fintype.card F - LinearMap.trace ℂ
        (unitaryPositiveNoncompactMatrices a b)
        (unitaryNilradicalCartanAction a b (fun _ ↦ 0) (Pi.single k 1))) -
      (signatureChosenCompactDualBasis E I F K P D hθ hD).repr Z.lowestWeight (.inr k) =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + Fintype.card E + Fintype.card F := by
  simp only [signature_compact_dual_coordinate_evaluation]
  exact signature_prescribed_unitary_translation_second_plane E I F K Q C Z hθ a ha b hgrading k hk
    _ (signatureChosenCompactPlane_second_ambient E I F K P hθ D hD k)

end ClassicalFPP.SectionSix
