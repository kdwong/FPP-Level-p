import ClassicalFPP.SectionFourCentralRadicalLieCoordinates
import ClassicalFPP.SectionFourCentralPairedSpan
import ClassicalFPP.SectionFourCentralFineSplit

/-! The compensated fine representation has zero differential on the
entire actual common Cartan. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "CI" => centralPairedFiberIndices n s
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "J" => centralOriginalInductionGeometry s hs hpos mu hmu hlen hform
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos mu hmu hlen hform

theorem centralOriginal_rhoM_plane_formula (H : (G).cartan) :
    (J).rhoM H = ∑ q : CI,
      planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q.val q.property
        ((E).symm ((J).cartanLift H).val)) 0 0 := by
  have hd := centralOriginalCartanRadical_determinant_differential
    s hs hpos mu hmu hlen hform ((J).cartanLift H)
  rw [relativeDeterminant_differential_trace] at hd
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (N).radical.V
    ((N).radical.action ((J).cartanLift H)) = _
  rw [hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem paired_plane_coordinate
    (i : Fin n) (hi : i.val < s) (q : CI) :
    planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q.val q.property
      ((E).symm ((J).cartanLift
        (centralOriginalPairedCartan s hs hpos mu hmu hlen hform i hi)).val)) 0 0 =
      if centralSplitAxisRepresentative s q.val = i then 1 else 0 := by
  let H := centralOriginalPairedCartan s hs hpos mu hmu hlen hform i hi
  let Z := ((J).cartanLift H).val
  let a := centralSplitAxisRepresentative s q.val
  have hval : H.val = originalNativeParameterElement n (centralCircleCoordinates i) := by
    change ((centralPairedCartanDirection i).val :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = _
    rw [centralPairedCartanDirection_parameter]
  have hZ : Z.val = originalNativeParameterElement n (centralCircleCoordinates i) :=
    ((J).cartanLift_include H).trans hval
  have hp := centralOrdinaryDerivedPlaneProjection_parameter s hs (centralCircleCoordinates i)
    (centralCircleCoordinates_paired s hs i hi) Z hZ q.val q.property
  have hc := congrArg (fun X : planeLie ↦ planeIsotropicLieMatrix X 0 0) hp
  rw [map_smul, planeIsotropicLieMatrix_H] at hc
  change planeIsotropicLieMatrix _ 0 0 = (centralCircleCoordinates i a : ℂ) * 1 at hc
  rw [mul_one] at hc
  refine hc.trans ?_
  change (centralCircleCoordinates i a : ℂ) = if a = i then 1 else 0
  have ha : a.val < s := q.property
  have hne : a ≠ i.rev := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_rev] at hv
    omega
  by_cases he : a = i
  · have hir : i ≠ i.rev := he ▸ hne
    simp [centralCircleCoordinates, Pi.single_apply, he, hir, Ne.symm hir]
  · simp [centralCircleCoordinates, Pi.single_apply, he, Ne.symm he, hne, Ne.symm hne]

theorem centralOriginalPairedCartan_rhoM (i : Fin n) (hi : i.val < s) :
    (J).rhoM (centralOriginalPairedCartan s hs hpos mu hmu hlen hform i hi) = 1 := by
  rw [centralOriginal_rhoM_plane_formula]
  simp_rw [paired_plane_coordinate]
  let r : CI := ⟨⟨i.val, by omega⟩, hi⟩
  rw [Finset.sum_eq_single r]
  · have hr : centralSplitAxisRepresentative s r.val = i := Fin.ext rfl
    rw [if_pos hr]
  · intro q _ hqr
    have hne : centralSplitAxisRepresentative s q.val ≠ i := by
      intro he
      apply hqr
      apply Subtype.ext
      apply Fin.ext
      have hh : q.val.val = i.val := congrArg (fun k : Fin n ↦ k.val) he
      exact hh
    rw [if_neg hne]
  · simp

/-- The central compact parameter equals the ordinary-Levi half-sum
on the whole common Cartan, including its split part. -/
theorem centralOriginal_lambda_eq_rhoM : (G).lambda = (J).rhoM := by
  let f : Module.Dual ℂ (G).cartan := (G).lambda - (J).rhoM
  have hsplit : ∀ H : (G).cartan,
      complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
        -H.val → f H = 0 := by
    intro H htheta
    have ht : (G).thetaCartan H = -H := by
      apply Subtype.ext
      exact ((G).theta_include H).trans htheta
    let HA : (G).splitSpace := ⟨H, by
      apply Module.End.mem_eigenspace_iff.mpr
      change (G).thetaCartan H = (-1 : ℂ) • H
      simpa only [neg_one_smul] using ht⟩
    have hc : (G).compactLift H = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change ((((G).compactLift H : (originalNativeCompactWeightData n).h) :
        (originalSymplecticCartanPair n).k) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = 0
      rw [(G).compactLift_include]
      simp [ht]
    have hl : (G).lambda H = 0 := by
      change originalNativeCompactWeight n (fun i ↦ (signedContent mu i : ℂ))
        ((G).compactLift H) = 0
      rw [hc, map_zero]
    change (G).lambda H - (J).rhoM H = 0
    rw [hl, OrdinaryInduction.SRV.rhoM_split_zero (J) HA, sub_self]
  have hpair : ∀ (i : Fin n) (hi : i.val < s),
      f (centralPairedCommonCartan s hs i hi) = 0 := by
    intro i hi
    have he : centralPairedCommonCartan s hs i hi =
        centralOriginalPairedCartan s hs hpos mu hmu hlen hform i hi := Subtype.ext rfl
    rw [he]
    change (G).lambda _ - (J).rhoM _ = 0
    rw [(centralOriginalPairedCartan_parameters s hs hpos mu hmu hlen hform i hi).1,
      centralOriginalPairedCartan_rhoM, sub_self]
  apply LinearMap.ext
  intro H
  exact sub_eq_zero.mp (centralCommonCartan_linear_zero_of_split_paired s hs f hsplit hpair H)

/-- Compensation by the actual SRV determinant character makes the
prescribed fine differential zero. The compact character is retained. -/
theorem centralOriginal_compensated_fine_zero
    (h42 : (K).Proposition42ForwardStatement)
    (gamma : Representations (J).cartanPair)
    (hgamma : OrdinaryInduction.IsFineAt gamma ((G).lambda - (G).rhoU)) :
    OrdinaryInduction.IsFineAt (pairCharacterTwist (K).tau gamma) 0 := by
  have h := (K).compensated_fine h42 gamma hgamma
  simpa only [centralOriginal_lambda_eq_rhoM s hs hpos mu hmu hlen hform, sub_self] using h

end ClassicalFPP.SectionFour
