import ClassicalFPP.SectionFourContentLeviProductCompatibility
import ClassicalFPP.SectionFourProductFirstHighest
import ClassicalFPP.SectionFourZeroFactorCartan

/-! Inclusion of the compact Levi of the retained symplectic factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


variable {n : ℕ} (c d : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "e" => zeroFirstProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "d₀" => d ∘ (e).symm ∘ Sum.inl
local notation "d₁" => d ∘ (e).symm ∘ Sum.inr
local notation "P" => originalGradedLeviPair n d
local notation "P₀" => originalGradedLeviPair r (d₀)
local notation "P₁" => originalGradedLeviPair k (d₁)
local notation "E" => zeroFactorProductLieEquiv c
local notation "A₀" => compactLeviCoordinateAlgebra r (d₀)
local notation "A₁" => compactLeviCoordinateAlgebra k (d₁)
local notation "Z" => zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)

/-- The first-factor Lie embedding depends only on the axes, once
the argument lies in the corresponding graded subalgebra. -/
theorem join_val (x : originalGradedLevi r (d₀)) :
    (contentLeviProductLieJoin d (e) (x,0)).val = ((E) (x.val,0)).val := by
  apply symplecticComplexification.injective
  apply Subtype.ext
  change contentLeviMatrix (contentLeviProductLieJoin d (e) (x,0)) =
    contentLeviMatrix (contentLeviProductLieJoin c (e) ((Z) x.val,0))
  rw [contentLeviProductLieJoin_matrix,contentLeviProductLieJoin_matrix]
  have he : contentLeviMatrix ((Z) x.val) = contentLeviMatrix x := by
    unfold contentLeviMatrix
    rw [zeroGradeLieEquiv_val]
  simp only [he] <;> rfl

variable (w : Fin ((contentLevelIndexSet c 0).card) → ℝ)
  (hw : d ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl = w)
  (hsep : ∀ i j, d ((zeroFirstProductAxes c).symm (.inl i)) ≠ d ((zeroFirstProductAxes c).symm (.inr j)))
local notation "Pw" => originalGradedLeviPair r w
local notation "Bw" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r w
local notation "Bd" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d

include hw hsep in
/-- Extension by zero preserves diagonal entries and strict upper
triangularity in the ordered original axes. -/
theorem tangent_extension (Y : AlgebraicGroupLieAlgebra ℂ Bw) :
    ∃ X : AlgebraicGroupLieAlgebra ℂ Bd,
      ((P).inclusion X).val = ((E) (((Pw).inclusion Y).val,0)).val ∧
      (∀ β, originalLeviNativeTangentMatrix r w Y = Matrix.diagonal β →
        originalLeviNativeTangentMatrix n d X =
          Matrix.diagonal (Sum.elim β (fun _ : Fin k ↦ (0 : ℂ)) ∘ (e))) ∧
      ((∀ i j, j ≤ i → originalLeviNativeTangentMatrix r w Y i j = 0) →
        ∀ i j, j ≤ i → originalLeviNativeTangentMatrix n d X i j = 0) := by
  subst w
  let φ := compactLeviProductComplexHopfEquiv d (e) hsep
  have hφ : originalCompactProductMatrixComparison n d (e) φ :=
    compactLeviProductComplexHopfEquiv_matrix d (e) hsep
  have hmono : StrictMono (fun i : Fin r ↦ (e).symm (.inl i)) := by
    simp only [zeroFirstProductAxes_zero]
    exact (contentLevelIndex c 0).strictMono
  refine ⟨originalCompactProductTangentLift d (e) φ Y 0, ?_,
    originalCompactProductTangentLift_first_diagonal d (e) φ hφ hsep Y,
    originalCompactProductTangentLift_first_upper d (e) φ hφ hsep hmono Y⟩
  let t := (productCoordinateTangentEquiv A₀ A₁).symm (Y,0)
  have ht : (productCoordinateTangentEquiv A₀ A₁) t = (Y,0) :=
    (productCoordinateTangentEquiv A₀ A₁).apply_symm_apply _
  have he : (productPairCoordinates (P₀) (P₁)).inclusion t = ((P₀).inclusion Y,0) := by
    exact (congrArg (Prod.map (P₀).inclusion (P₁).inclusion) ht).trans
      (Prod.ext rfl ((P₁).inclusion.map_zero))
  have h := originalGradedLevi_product_inclusion d (e) hsep t
  rw [he] at h
  exact (congrArg Subtype.val h.symm).trans (join_val c d ((P₀).inclusion Y))

end Retained

end ClassicalFPP.SectionFour
