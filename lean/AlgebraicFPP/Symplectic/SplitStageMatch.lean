import AlgebraicFPP.Symplectic.SplitStagedEntries
import AlgebraicFPP.Symplectic.SplitLevelSpectator
import AlgebraicFPP.Symplectic.SplitSublevelProduct
import ClassicalFPP.SectionFourOriginalNativeMatrixCoordinates

/-! The three subalgebras for relative induction on a retained level.
The unitary Levi is identified with the first summand of the refined Levi
by the original Lie inclusion on the same symplectic planes. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


section SublevelValues

open private restrictLeviEquiv from AlgebraicFPP.Symplectic.SplitSublevelProduct

section AbstractValue
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {L M : LieSubalgebra ℂ g}
    (i : M ≤ L) (U : LieSubalgebra ℂ L)
    (hU : ∀ u : L, u ∈ U ↔ u.val ∈ M)

private theorem restriction_val (x : M) :
    (restrictLeviEquiv i U hU x).val.val = x.val := rfl

private theorem restriction_symm_val (x : U) :
    ((restrictLeviEquiv i U hU).symm x).val = x.val.val := rfl

end AbstractValue

set_option allowUnsafeReducibility true in
attribute [local reducible] sublevelLieEquiv

variable {n m r : ℕ} (c d : Fin n → ℝ) (e : Fin n ≃ Fin m ⊕ Fin r)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "d₁" => d ∘ e.symm ∘ Sum.inl
local notation "d₂" => d ∘ e.symm ∘ Sum.inr
local notation "L₁" => originalRotationLeviLie m (c₁)
local notation "L₂" => originalRotationLeviLie r (c₂)
local notation "M₁" => originalRotationLeviLie m (d₁)
local notation "M₂" => originalRotationLeviLie r (d₂)
variable (h : originalRotationLeviLie m (d ∘ e.symm ∘ Sum.inl) ≤
    originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl))
  (K : LieSubalgebra ℂ (originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl)))
  (hk : ∀ x : originalRotationLeviLie m (c ∘ e.symm ∘ Sum.inl),
    ∀ y : originalRotationLeviLie r (c ∘ e.symm ∘ Sum.inr),
      (contentLeviProductLieJoin c e (x,y)).val ∈ originalRotationLeviLie n d ↔ x ∈ K)

private theorem sublevel_apply_val (x : M₁) :
    (sublevelLieEquiv c d e h K hk x).val.val = x.val :=
  restriction_val h K (joined_first_iff c d e K hk) x

private theorem sublevel_symm_val (x : K) :
    ((sublevelLieEquiv c d e h K hk).symm x).val = x.val.val :=
  restriction_symm_val h K (joined_first_iff c d e K hk) x

end SublevelValues

namespace LevelRefinement

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)
local notation "u" => fun i : Fin m ↦ compactFactorSigns p q i * t ((ι) i)
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie m (s₁)
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "E" => splitLevelProduct s a ha
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "t₁" => t ∘ (e).symm ∘ Sum.inl
local notation "t₂" => t ∘ (e).symm ∘ Sum.inr
local notation "L₁" => originalRotationLeviLie m (t₁)
local notation "P" => originalGradedLeviPair m (s₁)
local notation "P₂" => originalGradedLeviPair r (s₂)
local notation "P₁" => originalGradedLeviPair m (t₁)
local notation "J₁" => contentLeviProductLieJoin t (e)
local notation "D₂" => complementaryCover c F ho a ha

include hμ hm ho in
theorem block_intersections {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) :
    (∀ x : L, ∀ y : S, ((J) (x,y)).val ∈ originalGradedParabolic n (t) ↔ x ∈ B.parabolic) ∧
    (∀ x : L, ∀ y : S, ((J) (x,y)).val ∈ originalGradedLevi n (t) ↔ x ∈ B.levi) ∧
    (∀ x : L, ∀ y : S, ((J) (x,y)).val ∈ originalGradedRadical n (t) ↔
      x ∈ B.radical ∧ y = 0) := by
  refine ⟨fun x y ↦ ?_,fun x y ↦ ?_,fun x y ↦ ?_⟩
  · rw [B.parabolic_entries,hC]
    exact joined_parabolic μ hμ F hm ho a ha d hd hw x y
  · rw [B.levi_entries,hC]
    exact joined_levi μ hμ F hm ho a ha d hd hw x y
  · rw [B.radical_entries,hC]
    exact joined_radical μ hμ F hm ho a ha d hd hw x y

def blockEquiv {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) : (L₁) ≃ₗ⁅ℂ⁆ B.levi :=
  sublevelLieEquiv (s) (t) (e) (refined_first_le (c) F ho a ha) B.levi
    (block_intersections μ hμ F hm ho a ha hC hd hw B).2.1

set_option allowUnsafeReducibility true in
attribute [local reducible] blockEquiv

theorem blockEquiv_val {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) (x : L₁) :
    (blockEquiv μ hμ F hm ho a ha hC hd hw B x).val.val = x.val :=
  sublevel_apply_val (s) (t) (e) (refined_first_le (c) F ho a ha) B.levi
    (block_intersections μ hμ F hm ho a ha hC hd hw B).2.1 x

theorem blockEquiv_join {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D) (x : B.levi) (y : S) :
    ((J₁) ((blockEquiv μ hμ F hm ho a ha hC hd hw B).symm x,(D₂).lie y)).val =
      ((J) (x.val,y)).val :=
  joined_of_same_elements (t) (s) (e)
    ((blockEquiv μ hμ F hm ho a ha hC hd hw B).symm x) ((D₂).lie y) x.val y
    (sublevel_symm_val (s) (t) (e) (refined_first_le (c) F ho a ha) B.levi
      (block_intersections μ hμ F hm ho a ha hC hd hw B).2.1 x)
    (complementaryCover_val (c) F ho a ha y)

end LevelRefinement
end ClassicalFPP.SectionFour
