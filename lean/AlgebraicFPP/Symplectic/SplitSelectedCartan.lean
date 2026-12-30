import AlgebraicFPP.Symplectic.SplitFibreByReflection
import AlgebraicFPP.Symplectic.SplitRestoredSymmetry
import ClassicalFPP.ExternalSymplecticParameters
import ClassicalFPP.SectionFourPlateauParameters

/-! The fine parameter constructed from the selected module and ordinary lines. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))

variable (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (Nat.succ m)))
    (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)

/-- Each nonzero absolute-content fibre follows directly from the reflection
symmetry of the real parts of the restored labels. -/
theorem selected_fine_fibre (a : ℝ) (ha : 0 < a) (hlevel : ∃ i, |signedContent μ i| = a) :
    ∃ d, RealFineSupport.RealizesFibre (signedContent μ)
      (restoredFineRow μ hμ X δ hX hδ hw h23) a d := by
  obtain ⟨i,hi⟩ := hlevel
  have hc : signedContent μ ≠ 0 := by
    intro he
    rw [he,Pi.zero_apply,abs_zero] at hi
    exact ha.ne hi
  let I := contentTransformBottomLayerInput n μ hμ id monotone_id (fun _ ↦ rfl) hc X δ hX hδ hw
  let Q := contentTransformParabolic n μ hμ id monotone_id (fun _ ↦ rfl) hc
  let v := (B).repr ((I.selectedLevi h23).parameter + Q.rhoU)
  have hv : restoredFineRow μ hμ X δ hX hδ hw h23 = (fun j ↦ (v j).re) := by
    unfold restoredFineRow
    rw [dif_pos hc]
    rfl
  rw [hv]
  exact RealFineSupport.fibre_of_reflection μ hμ a ha _
    (selected_signed_symmetry μ hμ hc (I.selectedLevi h23)) ⟨i,hi⟩

include Λ hχ hr in
/-- The entire fine Cartan is obtained by taking the disjoint union of
the preceding fibres with the actual real lines of the central factor. -/
theorem selected_fine_cartan
    (L : OrdinaryLines)
    (hL : SelectedLines μ hμ X δ hX hδ hw h23 L (R := fun k ↦ @NormalLines k))
    (hn : ∀ i, 0 ≤ L.x i) :
    ∃ d : RealFineSupport, RealFineAt μ hμ X δ hX hδ hw h23 d ∧ d.HasLines L ∧
      ∃ s j b, d.Counts j b ∧ 2 * s + j + b = centralRank μ ∧
        CentralShape (centralWeight μ) s j b := by
  obtain ⟨l,s,j,b,hl,hlen,hf,ht⟩ := selectedLines_labels μ hμ X δ hX hδ hw h23 L hL
  obtain ⟨d,he,hc,hb⟩ := RealFineSupport.assemble (signedContent μ)
    (restoredFineRow μ hμ X δ hX hδ hw h23) l hl
    (selected_fine_fibre μ hμ X δ hX hδ hw h23)
  obtain ⟨htags,hcount⟩ := ht d he
  exact ⟨d,⟨⟨Λ,hχ,hr⟩,hc,hb,L,hL,htags,hn⟩,htags,s,j,b,hcount,hlen,hf⟩

end ClassicalFPP.SectionFour
