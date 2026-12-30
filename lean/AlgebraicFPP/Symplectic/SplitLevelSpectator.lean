import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitGradeRestriction
import AlgebraicFPP.Symplectic.SplitRefinedProduct
import ClassicalFPP.SectionFourSiteContentComplement

/-! The two grading functions on the complementary planes are odd
functions of one another. Thus the compact coordinate restriction
acts on the very same Lie algebra and preserves admissibility. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option diagnostics true
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


private def sameCoverWithValue {A B g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g]
    (L M : LieSubalgebra ℂ g) (P : GKCoordinates A L) (Q : GKCoordinates B M)
    (U : GKCoordinates A g) (φ : B →ₐc[ℂ] A)
    (h : L ≤ M) (k : M ≤ L) (hi : Function.Injective φ)
    (hp : AlgebraicPointsSeparate A)
    (hP : L.incl.comp P.inclusion = U.inclusion)
    (hQ : M.incl.comp (coordinateRestrictedPair Q φ).inclusion = U.inclusion)
    (hL : (L.incl.toLinearMap.rTensor A).comp P.adjoint.coact =
      U.adjoint.coact.comp L.incl.toLinearMap)
    (hM : (M.incl.toLinearMap.rTensor A).comp (coordinateRestrictedPair Q φ).adjoint.coact =
      U.adjoint.coact.comp M.incl.toLinearMap) :
    {D : AlgebraicCover Q P // ∀ z : L, (D.lie z).val = z.val} :=
  ⟨Regrading.sameCover L M P Q U φ h k hi hp hP hQ hL hM,fun _ ↦ rfl⟩

private def regradingCoverWithValue {m : ℕ} (b d : Fin m → ℝ)
    (hbd : ∀ i j, b i = b j → d i = d j)
    (hdb : ∀ i j, d i = d j → b i = b j)
    (h₁ : originalGradedLevi m b ≤ originalGradedLevi m d)
    (h₂ : originalGradedLevi m d ≤ originalGradedLevi m b) :
    {D : AlgebraicCover (originalGradedLeviPair m d) (originalGradedLeviPair m b) //
      ∀ z : originalGradedLevi m b, (D.lie z).val = z.val} :=
  sameCoverWithValue (originalGradedLevi m b) (originalGradedLevi m d)
    (originalGradedLeviPair m b) (originalGradedLeviPair m d) (originalCompactLeviAmbientPair m b)
    (contentCompactComplexStagesRestriction m b d hbd) h₁ h₂
    (Regrading.coordinates_injective b d hbd hdb)
    (inferInstance : (originalGradedLeviPair m b).Presentation).separates
    (originalGradedLeviPair_inclusion m b) (contentStagesAmbient_inclusion m b d hbd)
    (originalGradedLeviPair_adjoint m b) (contentStagesAmbient_adjoint m b d hbd)

namespace LevelRefinement

private theorem odd_le {n : ℕ} {b d : Fin n → ℝ} (f : ℝ → ℝ)
    (hf : ∀ x, f (-x) = -f x) (he : ∀ i, f (b i) = d i) :
    originalRotationLeviLie n b ≤ originalRotationLeviLie n d := by
  have h : d = f ∘ b := funext fun i ↦ (he i).symm
  rw [h]
  exact originalGradedLevi_le_contentTransform n b f hf

private theorem through {n : ℕ} {b d : Fin n → ℝ} (f : ℝ → ℝ)
    (he : ∀ i, f (b i) = d i) (i j : Fin n) (h : b i = b j) : d i = d j :=
  (he i).symm.trans ((congrArg f h).trans (he j))

variable {n : ℕ} (c : Fin n → ℝ) (F : ℝ → ℝ) (ho : ∀ x, F (-x) = -F x)
  (a : ℝ) (ha : 0 < a)
local notation "s" => F ∘ c
local notation "t" => refineLevel F a ∘ c
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "r" => (contentLocalComplementSet s a).card
local notation "e" => contentLocalProductAxes s a ha
local notation "s₂" => s ∘ (contentLocalProductAxes s a ha).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "t₁" => t ∘ (e).symm ∘ Sum.inl
local notation "t₂" => t ∘ (e).symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie m (s₁)
local notation "L₁" => originalRotationLeviLie m (t₁)
local notation "T" => originalRotationLeviLie r (t₂)

include ho in
theorem refined_separate (i : Fin m) (k : Fin r) : |t₁ i| ≠ |t₂ k| := by
  intro h
  apply contentLocalProductAxes_abs_disjoint (s) a ha i k
  have he (j : Fin n) : |s j| = collapse a |t j| := by
    rw [← oddMonotone_abs (collapse a) (collapse_monotone a) (collapse_odd a),
      show t j = refineLevel F a (c j) from rfl,restore ha ho] <;> rfl
  rw [he,he]
  exact congrArg (collapse a) h

include ho in
theorem refined_first_le : (L₁) ≤ (L) :=
  odd_le (collapse a) (collapse_odd a) (fun _ ↦ restore ha ho _)

include ho in
private theorem complementary (i : Fin r) :
    refineLevel id a (s₂ i) = t₂ i :=
  (exterior ha ho (contentLocalProductAxes_complement (s) a ha i)).symm

private def complementaryCoverData :
    {D : AlgebraicCover (originalGradedLeviPair r (t₂)) (originalGradedLeviPair r (s₂)) //
      ∀ z : S, (D.lie z).val = z.val} :=
  regradingCoverWithValue (s₂) (t₂)
    (through (refineLevel id a) (complementary c F ho a ha))
    (through (collapse a) (fun _ ↦ restore ha ho _))
    (odd_le (refineLevel id a) (odd (show ∀ x : ℝ, id (-x) = -id x from fun _ ↦ rfl) a) (complementary c F ho a ha))
    (odd_le (collapse a) (collapse_odd a) (fun _ ↦ restore ha ho _))

def complementaryCover :
    AlgebraicCover (originalGradedLeviPair r (t₂)) (originalGradedLeviPair r (s₂)) :=
  (complementaryCoverData c F ho a ha).val

theorem complementaryCover_val (y : S) :
    ((complementaryCover c F ho a ha).lie y).val = y.val :=
  (complementaryCoverData c F ho a ha).property y

end LevelRefinement
end ClassicalFPP.SectionFour
