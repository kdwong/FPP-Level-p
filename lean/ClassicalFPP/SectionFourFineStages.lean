import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourFineCoordinates

/-! Intrinsic and restored coordinates of the fine correspondent. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "B" => originalNativeFullWeightBasis n
local notation "c" => signedContent μ

theorem RealFineAt.parameter {d : RealFineSupport} (hd : RealFineAt μ hμ X δ hX hδ hw h23 d) :
    HasSplitParameter n (ABPTV.inCoordinates (splitSymplecticPresentation n) X) d :=
  ⟨X, ⟨CategoryTheory.Iso.refl _⟩, μ, hμ, δ, hX, hδ, hw, h23, hd⟩

theorem RealFineAt.restored {d : RealFineSupport} (hd : RealFineAt μ hμ X δ hX hδ hw h23 d) :
    HasRestoredCoordinates μ hμ X δ hX hδ hw h23 d := by
  unfold HasRestoredCoordinates
  rw [d.blocks_eq_signed,hd.2.2.1,Multiset.map_map]
  by_cases hc : c ≠ 0
  · rw [dif_pos hc]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, RealFineSupport.signedPair, restoredFineRow, dif_pos hc]
    split <;> simp
  · rw [dif_neg hc]
    have he := not_ne_iff.mp hc
    simp [he]

end ClassicalFPP.SectionFour
