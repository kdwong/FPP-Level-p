import ClassicalFPP.SectionFourCentralOriginalSplitProjection
import ClassicalFPP.SectionFourCentralSplitDimension

/-! The actual real split directions inside the common Cartan projection. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private abbrev centralG {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :=
  centralOriginalCartanGeometry s hs hpos mu hmu hlen hform

/-- The original real split direction, regarded as an element of the
negative eigenspace of the actual common Cartan involution. -/
def centralOriginalRealSplitElement {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (d : centralSplitFunctions s hs) :
    (centralG s hs hpos mu hmu hlen hform).splitSpace :=
  ⟨⟨(1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d,
      centralRealSplit_mem_commonCartan s hs d⟩, by
  let X : (centralG s hs hpos mu hmu hlen hform).cartan :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d,
      centralRealSplit_mem_commonCartan s hs d⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change (centralG s hs hpos mu hmu hlen hform).thetaCartan X = (-1 : ℂ) • X
  apply Subtype.ext
  have hθ := (centralG s hs hpos mu hmu hlen hform).theta_include X
  rw [neg_one_smul]
  change ((centralG s hs hpos mu hmu hlen hform).thetaCartan X).val = -X.val
  rw [hθ]
  exact centralRealSplit_theta s hs d⟩

/-- The real split directions form a real linear subspace of the
anti-invariant common Cartan. -/
def centralOriginalRealSplitLinear {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    centralSplitFunctions s hs →ₗ[ℝ]
      (centralG s hs hpos mu hmu hlen hform).splitSpace where
  toFun := centralOriginalRealSplitElement s hs hpos mu hmu hlen hform
  map_add' d e := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (d + e) =
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) +
        ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs e)
    rw [map_add, TensorProduct.tmul_add]
  map_smul' c d := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs (c • d) =
      c • ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)
    rw [map_smul, TensorProduct.tmul_smul]

theorem centralOriginalRealSplitLinear_injective {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    Function.Injective (centralOriginalRealSplitLinear s hs hpos mu hmu hlen hform) := by
  intro d e h
  have h' : (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs e :=
    congrArg (fun Y : (centralG s hs hpos mu hmu hlen hform).splitSpace ↦ Y.val.val) h
  apply centralRealSplitLinear_injective s hs
  simpa [complexificationPart_tmul] using
    congrArg (complexificationPart Complex.reLm) h'

/-- The original real split subspace has dimension (s+j+b). -/
theorem centralOriginalRealSplitLinear_range_finrank {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    Module.finrank ℝ (LinearMap.range
      (centralOriginalRealSplitLinear s hs hpos mu hmu hlen hform)) = s + j + b := by
  rw [← (LinearEquiv.ofInjective
    (centralOriginalRealSplitLinear s hs hpos mu hmu hlen hform)
    (centralOriginalRealSplitLinear_injective s hs hpos mu hmu hlen hform)).finrank_eq]
  rw [centralSplitFunctions_finrank]
  omega

theorem centralOriginalRealSplitElement_projection {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (d : centralSplitFunctions s hs) :
    centralOriginalSplitProjection s hs hpos mu hmu hlen hform
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
        centralOriginalRealSplitElement s hs hpos mu hmu hlen hform d := by
  let Y := centralOriginalRealSplitElement s hs hpos mu hmu hlen hform d
  have h := centralOriginalSplitProjection_cartan s hs hpos mu hmu hlen hform Y.val
  have he : ((centralG s hs hpos mu hmu hlen hform).splitPart Y.val :
      (centralG s hs hpos mu hmu hlen hform).splitSpace) = Y :=
    (centralG s hs hpos mu hmu hlen hform).splitPart_id Y
  have hYval : Y.val.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := by
    dsimp [Y, centralOriginalRealSplitElement]
  apply Subtype.ext
  rw [← hYval]
  exact h.trans (congrArg Subtype.val he)

end ClassicalFPP.SectionFour
