import AlgebraicFPP.SelectedCharacterRepresentative
import ClassicalFPP.SectionFourProposition45Auxiliary
import SharedGK.Modules.Basic
import ClassicalFPP.SymplecticSpectralGap
import ClassicalFPP.SectionFourProposition45AtCut
import AlgebraicFPP.HCTheorem23SelectedConstituent
import ClassicalFPP.SectionFourDualFirstLevel
import Batteries.Tactic.OpenPrivate

/-! Reflection of an unpaired coordinate of the fine infinitesimal character. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4600

namespace ClassicalFPP.SectionFour
open scoped MovingSignInstances
attribute [local instance 100] LieRing.ofAssociativeRing


/-- An inducing datum for the fine parabolic has a restored coordinate
of magnitude at least $h$ on the axes of compact weight zero. When all
compact weights vanish the entire group is the zero factor. -/
def HasMovingZeroAxis {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation n).pair) (h : ℝ) : Prop :=
  ∀ hf : signedContent μ ≠ 0,
    ∃ Z : ABPTV.CorrespondingLeviDatum (originalContentBottomLayerCartan n μ hμ hf) X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))),
      ∃ i, signedContent μ i = 0 ∧
        h ≤ |((originalNativeFullWeightBasis n).repr
          (Z.parameter + (originalContentParabolic n μ hμ hf).rhoU) i).re|

/-- The absolute spectrum and every gap in it are preserved under
the involution reversing the compact chamber. -/
theorem centralDual_absolute_gap {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap
      (Set.range fun i ↦ |((originalNativeFullWeightBasis n).repr Λ i).re|) ℓ h) :
    ∃ ξ : Module.Dual ℂ (originalNativeFullCartan n),
      HasInfinitesimalCharacter (centralDualObject n X).obj.lieAction
        ((originalLowestPositiveCartan n (dualWeight μ) (dualWeight_antitone μ hμ)).centralCharacter ξ) ∧
      (∀ i, ((originalNativeFullWeightBasis n).repr ξ i).im = 0) ∧
      AbsoluteSpectralGap (Set.range fun i ↦ |((originalNativeFullWeightBasis n).repr ξ i).re|) ℓ h := by
  obtain ⟨ξ, hξ, hreal, he⟩ := centralDualHC_real_parameter μ hμ X Λ hχ hr
  refine ⟨ξ, hξ, hreal, ?_⟩
  have hset : (Set.range fun i ↦ |((originalNativeFullWeightBasis n).repr ξ i).re|) =
      (Set.range fun i ↦ |((originalNativeFullWeightBasis n).repr Λ i).re|) := by
    ext t
    have hs := Iff.of_eq (congrArg (fun S : Multiset ℝ ↦ t ∈ S) he)
    simpa only [coordinateAbsoluteRealSpectrum, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and, Set.mem_range] using hs
  rwa [hset]

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
open Representations

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
  (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
  (hwt : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))

local notation "I_f" hf =>
  originalContentBottomLayerInput n μ hμ hf X δ hX hδ hwt

local notation "Xᵈ" => centralDualObject n X
local notation "δᵈ" => centralDualCompactType δ
local notation "μᵈ" => dualWeight μ
local notation "hμᵈ" => dualWeight_antitone μ hμ
local notation "hXᵈ" => centralDualObject_irreducible n X hX
local notation "hδᵈ" => centralDualHC_lowest n X δ hδ
local notation "hwtᵈ" => centralDualCompact_highest_integral n δ μ hwt

variable (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X, v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
  (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
  (hΛreal : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)
  {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
  (hgap : ∀ i, |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re| ≤ ℓ ∨
    h ≤ |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re|)


include hX hδ hwt hH hpos Λ hΛ hΛreal hℓ hwidth hgap in
/-- Both orientations admit a large restored coordinate of compact
weight zero. For the reflected orientation the Levi character and
the grading labels are transported by the same permutation. -/
theorem movingZeroAxis_both
    (hirr : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)))
    (hU : ∀ (content : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |content i| = a) → ContentLevelUnitaryTheorems content a ha)
    (hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (Nat.succ m))
      (originalCompact_isLinearlyReductive (Nat.succ m)) X)
    (hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    HasMovingZeroAxis μ hμ X h ∧ HasMovingZeroAxis μᵈ hμᵈ Xᵈ h := by
  let h23 := symplecticTheorem23
  proof_checkpoint "moving axis: parameter"
  have haxis (hf : signedContent μ ≠ 0) :=
    original_proposition43_high_restored_zero_axis μ hμ hf X δ hX hδ hwt (h23 n) hirr
      (proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hwt (h23 n) hf H hH hU Λ hΛ hΛreal)
      H hH hpos hno Λ hΛ hΛreal hℓ (by linarith only [hwidth]) hgap hocc
  constructor
  · intro hf
    exact ⟨(I_f hf).selectedLevi (h23 n), haxis hf⟩
  proof_checkpoint "moving axis: dual"
  intro hf'
  have hf : signedContent μ ≠ 0 := by
    intro hz
    apply hf'
    funext i
    change signedContent (dualWeight μ) i = 0
    rw [dualWeight_signedContent, show signedContent μ i.rev = 0 from congrFun hz i.rev, neg_zero]
  proof_checkpoint "moving axis: selected Levi"
  let Z := (I_f hf).selectedLevi (h23 n)
  let C' := originalContentBottomLayerCartan n μᵈ hμᵈ hf'
  let Q' := originalContentParabolic n μᵈ hμᵈ hf'
  let I' := originalContentBottomLayerInput n μᵈ hμᵈ hf' Xᵈ δᵈ hXᵈ hδᵈ hwtᵈ
  let Z' := I'.selectedLevi (h23 n)
  proof_checkpoint "moving axis: chamber"
  let ch := Classical.choice (centralDualFineChamber_exists n μ hμ hf hf')
  have restored := centralDualFine_restored_character n μ hμ hf hf' ch Z.inducing Z.parameter Z.character
  refine restored.elim fun ξ ex ↦ ex.elim fun σ hσ ↦ ?_
  have hξ := hσ.1
  have hlabel := hσ.2.1
  have hcoord := hσ.2.2
  proof_checkpoint "moving axis: character"
  have hχ : Q'.HasLeviInfinitesimalCharacter Z'.inducing ξ :=
    centralDualFine_selected_character n μ hμ hf hf' (h23 n) X δ hX hδ hwt ξ
      (centralDualFine_compactPacket n μ hμ hf hf' X Z) hξ
  proof_checkpoint "moving axis: transport"
  refine Z'.exists_with_parameter ξ hχ
    (fun ω ↦ ∃ i, signedContent μᵈ i = 0 ∧
      h ≤ |((originalNativeFullWeightBasis n).repr
        (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance ω Q'.rhoU) i).re|) ?_
  proof_checkpoint "moving axis: axis"
  refine (haxis hf).elim fun i hi ↦ (σ.surjective i).elim fun j hj ↦ ?_
  have hz := (congrArg (signedContent μ) hj).trans hi.1
  refine ⟨j, abs_eq_zero.mp ((hlabel j).trans ((congrArg abs hz).trans abs_zero)), ?_⟩
  have hval := congrArg (fun k : Fin n ↦ |((originalNativeFullWeightBasis n).repr
    (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Z.parameter
      (originalContentParabolic n μ hμ hf).rhoU) k).re|) hj
  exact hi.2.trans_eq ((hcoord j).trans hval).symm

end ClassicalFPP.SectionFour
