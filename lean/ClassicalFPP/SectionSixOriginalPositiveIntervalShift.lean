import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOriginalNilradicalTrace
import ClassicalFPP.SectionSixPlaneShiftCounts

/-! The prescribed original lowest weights on positive orthogonal grading levels. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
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
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [ρP : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The original noncompact determinant weight on a positive first-row plane. -/
theorem signature_bottomLayer_shift_positive_first_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (i : I) (hi : 0 < a i) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (Pi.single i 1) (fun _ ↦ 0)) :
    C.noncompactShift T =
      (Fintype.card F : ℂ) + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
        ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ) := by
  rw [signature_bottomLayer_shift_trace_rectangle E I F K Q C hθ a b hgrading
    T (Pi.single i 1) (fun _ ↦ 0) hT]
  simpa only [Complex.ofReal_one, mul_one] using
    (rectangle_real_positive_first_plane (E := E) (F := F) a b hb i hi 1)

/-- The original noncompact determinant weight on a positive second-row plane. -/
theorem signature_bottomLayer_shift_positive_second_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (k : K) (hk : 0 < b k) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun _ ↦ 0) (Pi.single k 1)) :
    C.noncompactShift T =
      (Fintype.card E : ℂ) + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
        ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ) := by
  rw [signature_bottomLayer_shift_trace_rectangle E I F K Q C hθ a b hgrading
    T (fun _ ↦ 0) (Pi.single k 1) hT]
  simpa only [Complex.ofReal_one, mul_one] using
    (rectangle_real_positive_second_plane (E := E) (F := F) a ha b k hk 1)

variable {X : HC.{u} ρP.pair} {μ lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

/-- The prescribed Levi lowest weight, rather than an independently chosen row weight. -/
theorem signature_prescribed_lowest_positive_first_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (i : I) (hi : 0 < a i) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (Pi.single i 1) (fun _ ↦ 0)) :
    Z.lowestWeight T = μ T -
      ((Fintype.card F : ℂ) + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
        ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ)) := by
  have h := LinearMap.congr_fun Z.weight_shift T
  change μ T = Z.lowestWeight T + C.noncompactShift T at h
  rw [signature_bottomLayer_shift_positive_first_plane E I F K Q C hθ a b hb hgrading i hi T hT] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- The second-row coordinate of the same prescribed original Levi lowest weight. -/
theorem signature_prescribed_lowest_positive_second_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (k : K) (hk : 0 < b k) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun _ ↦ 0) (Pi.single k 1)) :
    Z.lowestWeight T = μ T -
      ((Fintype.card E : ℂ) + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
        ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ)) := by
  have h := LinearMap.congr_fun Z.weight_shift T
  change μ T = Z.lowestWeight T + C.noncompactShift T at h
  rw [signature_bottomLayer_shift_positive_second_plane E I F K Q C hθ a ha b hgrading k hk T hT] at h
  exact eq_sub_iff_add_eq.mpr h.symm

end ClassicalFPP.SectionSix
