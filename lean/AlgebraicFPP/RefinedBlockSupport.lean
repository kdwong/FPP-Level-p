import AlgebraicFPP.PairedGradingSupport
import AlgebraicFPP.OrthogonalBlockDecomposition
import ClassicalFPP.IsotropicRescaling

/-! Restriction of a refined orthogonal grading to an isotropically
normalized pair of levels. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open IsotropicRescaling
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))

def blockEntries : g →ₗ⁅ℂ⁆ Matrix J J ℂ :=
  (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)).incl.comp φ.toLieHom

theorem blockEntries_injective : Function.Injective (blockEntries φ) :=
  fun _ _ h ↦ φ.injective (Subtype.ext h)

private theorem rescale_eq_zero (w : J → ℂˣ) (X : Matrix J J ℂ) (i j : J) :
    rescale w X i j = 0 ↔ X i j = 0 := by
  have h : ratio w i j ≠ 0 := Units.ne_zero (w i / w j)
  rw [rescale_apply,mul_eq_zero,or_iff_right h]

variable {I : Type} [Fintype I] [DecidableEq I] {s : Set J}
    {d : J → ℂ} {a : ℂ} {j : I → J}

theorem PairedLevel.rescaled_entries (E : PairedLevel o s d a j)
    (H : g) (hd : (φ H).val = diagonal d) (v : J → ℝ)
    (hv : ∀ i, v (o i) = -v i) (hfix : ∀ b c, b ∉ s → d b = d c → v b = v c)
    (w : J → ℂˣ) (p : ℝ → Prop) (x : block φ s H) (y : block φ sᶜ H) :
    (∀ b c, p (v b - v c) → blockEntries φ (x.val + y.val) b c = 0) ↔
      (∀ i k, p (v (j i) - v (j k)) → rescale w (φ x.val).val (j i) (j k) = 0) ∧
        (p 0 → y = 0) := by
  have h := E.refined_support_iff v hv p hfix (φ x.val) (φ y.val).val x.property.1 y.property.1
    ((centralizer_coordinates φ H d hd x.val).mp x.property.2)
    ((centralizer_coordinates φ H d hd y.val).mp y.property.2)
  have hz : (φ y.val).val = 0 ↔ y = 0 := by
    constructor
    · intro he
      apply Subtype.ext
      apply blockEntries_injective φ
      rw [show (0 : block φ sᶜ H).val = (0 : g) from rfl,map_zero]
      exact he
    intro he
    rw [he,show (0 : block φ sᶜ H).val = (0 : g) from rfl,map_zero]
    rfl
  rw [hz] at h
  rw [map_add]
  simp only [rescale_eq_zero]
  exact h

end ClassicalFPP.CompactFactor
