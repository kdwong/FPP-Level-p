import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralPairedSpan
import ClassicalFPP.SectionFourCentralPairedFineParameter
import ClassicalFPP.SectionFourCentralFineSplit

/-! The full fine differential of the actual selected central Levi module. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n

/-- The compact fine differential in the mixed diagonal coordinates.
Only the differences of the two coordinates of each paired axis occur. -/
theorem centralOriginalFineParameter_diagonal
    (hsplit : ∀ H : (G).splitSpace, ((G).lambda - (G).rhoU) H.val = 0)
    (H : (G).cartan) :
    let z := (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag
    ((G).lambda - (G).rhoU) H =
      -((n : ℂ) - s) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s), (z i - z i.rev) := by
  have hs' (T : centralCommonCartan s hs)
      (hθ : complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) T.val =
        -T.val) : ((G).lambda - (G).rhoU) T = 0 := by
    have hθG : (G).thetaCartan T = -T := by
      apply Subtype.ext
      exact ((G).theta_include T).trans hθ
    exact hsplit ⟨T, Module.End.mem_eigenspace_iff.mpr (by
      change (G).thetaCartan T = (-1 : ℂ) • T
      simpa only [neg_one_smul] using hθG)⟩
  dsimp only
  let f : Module.Dual ℂ (centralCommonCartan s hs) := (G).lambda - (G).rhoU
  change f H = _
  refine (centralCommonCartan_eval_of_split_zero s hs f hs' H).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have his : i.val < s := (Finset.mem_filter.mp hi).2
  have hpair : centralPairedCommonCartan s hs i his =
      centralOriginalPairedCartan s hs hpos μ hμ hlen hform i his :=
    Subtype.ext rfl
  have hf : f (centralPairedCommonCartan s hs i his) = -2 * ((n : ℂ) - s) :=
    (congrArg f hpair).trans
      (centralOriginalPairedCartan_fine_differential s hs hpos μ hμ hlen hform i his)
  rw [dif_pos his, hf,
    centralAntiComponent, centralPairedAxes_apply, if_pos (Or.inl his)]
  ring

/-- On the entire actual common Cartan, the lowest weight of the selected
Levi representation has the differential required of a fine character.
The statement identifies a differential; it does not assert that the
corresponding full compact-group representation occurs. -/
theorem centralOriginalSelectedLevi_full_fine_differential
    (h42 : (K).Proposition42ForwardStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (H : (G).cartan) :
    ((originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
      X δ hX hlow hweight).selectedLevi h23).lowestWeight
        ((G).compactLift H) = ((G).lambda - (G).rhoU) H := by
  let Z := (originalContentBottomLayerInput n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
    X δ hX hlow hweight).selectedLevi h23
  let f : Module.Dual ℂ (G).cartan :=
    Z.lowestWeight.comp (G).compactLift - ((G).lambda - (G).rhoU)
  have hsplit : ∀ H : (G).cartan,
      complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
        -H.val → f H = 0 := by
    intro H hθ
    have hθG : (G).thetaCartan H = -H := by
      apply Subtype.ext
      exact ((G).theta_include H).trans hθ
    let HA : (G).splitSpace := ⟨H, by
      apply Module.End.mem_eigenspace_iff.mpr
      change (G).thetaCartan H = (-1 : ℂ) • H
      simpa only [neg_one_smul] using hθG⟩
    have hcompact : (G).compactLift H = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      change ((((G).compactLift H : (originalNativeCompactWeightData n).h) :
        (P).k) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = 0
      rw [(G).compactLift_include]
      simp [hθG]
    have hfine := centralOriginalFineParameter_split_zero
      s hs hpos μ hμ hlen hform h42 HA
    change Z.lowestWeight ((G).compactLift H) -
      ((G).lambda - (G).rhoU) H = 0
    rw [hcompact, map_zero]
    rw [hfine]
    ring
  have hpair : ∀ (i : Fin n) (hi : i.val < s),
      f (centralPairedCommonCartan s hs i hi) = 0 := by
    intro i hi
    have he : centralPairedCommonCartan s hs i hi =
        centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi :=
      Subtype.ext rfl
    rw [he]
    change Z.lowestWeight ((G).compactLift
        (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi)) -
      ((G).lambda - (G).rhoU)
        (centralOriginalPairedCartan s hs hpos μ hμ hlen hform i hi) = 0
    exact sub_eq_zero.mpr (centralOriginalSelectedLevi_paired_fine_differential
      s hs hpos μ hμ hlen hform h23 X δ hX hlow hweight i hi)
  have hzero := centralCommonCartan_linear_zero_of_split_paired s hs f hsplit hpair H
  exact sub_eq_zero.mp hzero

end ClassicalFPP.SectionFour
