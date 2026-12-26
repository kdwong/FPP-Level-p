import ClassicalFPP.SectionSixRectangleTrace
import ClassicalFPP.SectionSixBottomLayerTrace
import ClassicalFPP.SectionSixSignatureCoordinates

/-! The original signature-group noncompact shift as an explicit rectangular weight sum. -/

noncomputable section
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
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

theorem signature_bottomLayer_shift_trace_rectangle
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (T : D.h) (a' : I → ℝ) (b' : K → ℝ)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a' b') :
    C.noncompactShift T =
      ∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
        ((compactRowWeight E I a' p.val.1 : ℂ) - (compactRowWeight F K b' p.val.2 : ℂ)) := by
  let f := signaturePairedComplexificationEquiv E I F K
  let w := signatureCompactWeight E I F K a b
  let dL := fun i : CompactRowIndex E I ↦ (compactRowWeight E I a' i : ℂ)
  let dR := fun j : CompactRowIndex F K ↦ (compactRowWeight F K b' j : ℂ)
  let d := Sum.elim dL dR
  have hw := signatureCompactWeight_opposite E I F K a b
  have hG : (f (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val =
      Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    rw [hgrading]
    exact signaturePairedComplexificationEquiv_grading E I F K a b
  have hTheta (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
      (f (complexificationLieEquiv P.theta z)).val =
        matrixTheta (orthogonalRowColor E I F K) (f z).val := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta E I F K z
  have hdL (i : CompactRowIndex E I) : dL (compactRowOpposite E I i) = -dL i := by
    dsimp only [dL]
    rw [compactRowWeight_opposite, Complex.ofReal_neg]
  have hdR (j : CompactRowIndex F K) : dR (compactRowOpposite F K j) = -dR j := by
    dsimp only [dR]
    rw [compactRowWeight_opposite, Complex.ofReal_neg]
  have hd (i : OrthogonalCompactIndex E I F K) : d (orthogonalCompactOpposite E I F K i) = -d i := by
    rcases i with i | j
    · exact hdL i
    · exact hdR j
  have hTd : (f ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val = Matrix.diagonal d := by
    calc
      _ = Matrix.diagonal (fun i ↦ (signatureCompactWeight E I F K a' b' i : ℂ)) := by
        rw [hT]
        exact signaturePairedComplexificationEquiv_grading E I F K a' b'
      _ = Matrix.diagonal d := by
        congr 1
        funext i
        rcases i with i | j <;> rfl
  have ht := orthogonal_bottomLayer_shift_trace Q C (orthogonalCompactOpposite E I F K)
    (orthogonalCompactOpposite_involutive E I F K) w hw (orthogonalRowColor E I F K)
    f hG hTheta T d hd hTd
  have hr := noncompact_nilradical_trace_rectangle
    (compactRowOpposite E I) (compactRowOpposite_involutive E I)
    (compactRowOpposite F K) (compactRowOpposite_involutive F K)
    (compactRowWeight E I a) (compactRowWeight_opposite E I a)
    (compactRowWeight F K b) (compactRowWeight_opposite F K b) dL hdL dR hdR
  have hcolor : orthogonalRowColor E I F K = Sum.elim (fun _ ↦ true) (fun _ ↦ false) := by
    funext i
    rcases i with i | j <;> rfl
  rw [hcolor] at ht
  dsimp only [w, signatureCompactWeight, orthogonalCompactOpposite, d] at ht
  exact ht.trans hr

end ClassicalFPP.SectionSix
