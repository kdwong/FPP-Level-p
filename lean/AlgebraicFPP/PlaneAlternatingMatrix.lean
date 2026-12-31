import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSkewChart
import ClassicalFPP.SectionSixMatrixCongruence

/-! Alternating coordinates for the centralizer of a diagonal element
of an orthogonal Lie algebra. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}


attribute [local instance 100] LieRing.ofAssociativeRing
namespace Alternating
variable [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ}
    (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
    (hs : Dᵀ = D) {U : Matrix ι ι ℂ} (hu : U * D = 1)

def form : g →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := D * (φ X).val
  map_add' X Y := by rw [map_add];exact Matrix.mul_add _ _ _
  map_smul' c X := by rw [map_smul];exact Matrix.mul_smul _ _ _

theorem skew_iff (X : Matrix ι ι ℂ) (hd : Dᵀ = D) :
    X ∈ skewAdjointMatricesLieSubalgebra D ↔ (D * X)ᵀ = -(D * X) := by
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
  change Xᵀ * D = D * (-X) ↔ _
  rw [transpose_mul,hd,Matrix.mul_neg]

include hu in
theorem injective : Function.Injective (form φ) := by
  intro X Y h
  change D * (φ X).val = D * (φ Y).val at h
  apply φ.injective
  apply Subtype.ext
  change (φ X).val = (φ Y).val
  simpa only [←Matrix.mul_assoc,hu,Matrix.one_mul] using congrArg (fun M ↦ U*M) h

include hs in
theorem skew (X : g) (i j : ι) : form φ X i j = -form φ X j i :=
  congrArg (fun W : Matrix ι ι ℂ ↦ W j i) ((skew_iff _ hs).mp (φ X).property)

include hs hu in
theorem onto (Y : Matrix ι ι ℂ) (h : ∀ i j, Y i j = -Y j i) :
    ∃ X : g, form φ X = Y := by
  have hh : D * (U * Y) = Y := by rw [←Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]
  have ht : U * Y ∈ skewAdjointMatricesLieSubalgebra D := by
    rw [skew_iff _ hs,hh]
    exact Matrix.ext fun i j ↦ h j i
  obtain ⟨X,hX⟩ := φ.surjective ⟨U * Y,ht⟩
  change φ X = ⟨U * Y,ht⟩ at hX
  exact ⟨X,show D * (φ X).val = Y by rw [hX]; exact hh⟩

theorem action (he : (φ H).val = Matrix.diagonal (fun i ↦ (h i:ℂ))) (X : g) (p q : ι) :
    form φ ⁅H,X⁆ p q = (↑(-(h p + h q)):ℂ) * form φ X p q := by
  have hh := (φ H).property
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule] at hh
  have ha : (φ H).valᵀ * D = -(D * (φ H).val) :=
    (show (φ H).valᵀ * D = D * (-(φ H).val) from hh).trans (Matrix.mul_neg _ _)
  have hb : D * (φ H).val = -((φ H).valᵀ * D) := by rw [ha,neg_neg]
  change (D * (φ ⁅H,X⁆).val) p q = _ * (D * (φ X).val) p q
  rw [LieEquiv.map_lie]
  change (D * ((φ H).val * (φ X).val - (φ X).val * (φ H).val)) p q = _
  rw [Matrix.mul_sub,←Matrix.mul_assoc,hb,Matrix.neg_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc D (φ X).val,he,Matrix.diagonal_transpose,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_neg,Complex.ofReal_add]
  ring

#print axioms action
end Alternating
end ClassicalFPP.SectionSeven.PlaneEnd
