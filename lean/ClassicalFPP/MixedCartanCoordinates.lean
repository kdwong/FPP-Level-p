import ClassicalFPP.MixedCartanDiagonalization
import ClassicalFPP.SectionFourOriginalFullCartan
import ClassicalFPP.SectionSixMatrixCongruence

/-! The common complex Cartan obtained from the actual real mixed frame. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.MixedCartanCoordinates

attribute [local instance] LieRing.ofAssociativeRing
open SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "MR" => Matrix I I ℝ
local notation "MC" => Matrix I I ℂ
local notation "NR" => Matrix (I ⊕ I) (I ⊕ I) ℝ
local notation "NC" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "spR" => LieAlgebra.Symplectic.sp I ℝ
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ
local notation "φ" => algebraMap ℝ ℂ

def complexifyGroup : Matrix.symplecticGroup I ℝ →* Matrix.symplecticGroup I ℂ where
  toFun S := ⟨S.val.map φ, SymplecticGroup.map_mem S.property φ⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero φ) (map_one φ))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

private theorem complex_symmetric (B : MR) (hs : B.transpose = B) :
    (B.map φ).transpose = B.map φ := by
  rw [← Matrix.transpose_map, hs]

private theorem complex_square (B : MR) (hi : B * B = 1) : B.map φ * B.map φ = 1 := by
  rw [← Matrix.map_mul, hi]
  exact Matrix.map_one _ (map_zero φ) (map_one φ)

/-- The real symplectic change of basis followed by its complex phase lift. -/
def element (B : MR) (hs : B.transpose = B) (hi : B * B = 1) : Matrix.symplecticGroup I ℂ :=
  complexifyGroup (RealMixedCartan.element B hs hi) *
    MixedCartanDiagonalization.element (B.map φ) (complex_symmetric B hs) (complex_square B hi)

variable (B : Matrix I I ℝ) (hs : B.transpose = B) (hi : B * B = 1)
include B hs hi

theorem element_matrix :
    (element B hs hi).val =
      (RealMixedCartan.change B).map φ * MixedCartanDiagonalization.change (B.map φ) := rfl

theorem element_inverse :
    ((element B hs hi)⁻¹).val =
      MixedCartanDiagonalization.reverse (B.map φ) * (RealMixedCartan.reverse B).map φ := by
  unfold element
  rw [_root_.mul_inv_rev, ← map_inv complexifyGroup]
  change ((MixedCartanDiagonalization.element (B.map φ) _ _)⁻¹).val *
    ((RealMixedCartan.element B hs hi)⁻¹).val.map φ = _
  rw [MixedCartanDiagonalization.element_inverse, RealMixedCartan.element_inverse]

/-- The common coordinates preserve every actual real split parameter. -/
theorem conjugate_real_split (D : MR) (hc : B * D = D * B) :
    ((element B hs hi)⁻¹).val * (RealMixedCartan.splitElement B D).map φ *
      (element B hs hi).val = Matrix.fromBlocks (D.map φ) 0 0 (-(D.map φ)) := by
  have hreal : RealMixedCartan.reverse B * RealMixedCartan.splitElement B D *
      RealMixedCartan.change B = RealMixedCartan.splitDiagonal D := by
    rw [← RealMixedCartan.conjugate_split B D hi hc]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (RealMixedCartan.reverse B)
      (RealMixedCartan.change B), RealMixedCartan.reverse_mul_change B hi,
      Matrix.one_mul, RealMixedCartan.reverse_mul_change B hi, Matrix.mul_one,
      ← Matrix.mul_assoc (RealMixedCartan.change B) (RealMixedCartan.reverse B),
      RealMixedCartan.change_mul_reverse B hi]
  have hd : (RealMixedCartan.splitDiagonal D).map φ =
      Matrix.fromBlocks (D.map φ) 0 0 (-(D.map φ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [RealMixedCartan.splitDiagonal, Matrix.fromBlocks]
  have hcc : B.map φ * D.map φ = D.map φ * B.map φ := by
    simpa only [Matrix.map_mul] using congrArg (fun X : MR ↦ X.map φ) hc
  rw [element_matrix, element_inverse]
  calc
    _ = MixedCartanDiagonalization.reverse (B.map φ) *
        ((RealMixedCartan.reverse B * RealMixedCartan.splitElement B D *
          RealMixedCartan.change B).map φ) * MixedCartanDiagonalization.change (B.map φ) := by
      simp only [Matrix.map_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hreal, hd]
      exact MixedCartanDiagonalization.conjugate_split _ _ (complex_square B hi) hcc

/-- The same coordinates identify the original real compact rotation,
including its sign and its exact scalar. -/
theorem conjugate_real_compact (L : MR) (ha : B * L = -(L * B)) :
    ((element B hs hi)⁻¹).val * (RealMixedCartan.compactElement L).map φ *
      (element B hs hi).val =
      Matrix.fromBlocks (-Complex.I • L.map φ) 0 0 (Complex.I • L.map φ) := by
  have hreal := RealMixedCartan.conjugate_compact B L hi ha
  have hd : (Matrix.fromBlocks (-(L * B)) 0 0 (-(L * B))).map φ =
      Matrix.fromBlocks (-(L.map φ * B.map φ)) 0 0 (-(L.map φ * B.map φ)) := by
    have hm : (L * B).map φ = L.map φ * B.map φ := Matrix.map_mul
    rw [← hm]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks]
  have hca : B.map φ * L.map φ = -(L.map φ * B.map φ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [ha]
    ext i j
    exact map_neg φ ((L * B) i j)
  rw [element_matrix, element_inverse]
  calc
    _ = MixedCartanDiagonalization.reverse (B.map φ) *
        ((RealMixedCartan.reverse B * RealMixedCartan.compactElement L *
          RealMixedCartan.change B).map φ) * MixedCartanDiagonalization.change (B.map φ) := by
      simp only [Matrix.map_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hreal, hd]
      exact MixedCartanDiagonalization.conjugate_compact _ _ (complex_square B hi) hca

@[instance_reducible] private def elementInvertible : Invertible (element B hs hi).val :=
  invertibleOfLeftInverse _ ((element B hs hi)⁻¹).val
    (congrArg Subtype.val (inv_mul_cancel (element B hs hi)))

/-- The actual symplectic Lie algebra isomorphism defined by the displayed matrix. -/
def lieCoordinates (B : MR) (hs : B.transpose = B) (hi : B * B = 1) : spC ≃ₗ⁅ℂ⁆ spC :=
  SectionSix.orthogonalFormCongruence (Matrix.J I ℂ) (Matrix.J I ℂ)
    (element B hs hi).val (elementInvertible B hs hi)
    (SymplecticGroup.mem_iff'.mp (element B hs hi).property)

theorem lieCoordinates_matrix (X : spC) :
    (lieCoordinates B hs hi X).val = ((element B hs hi)⁻¹).val * X.val * (element B hs hi).val :=
  SectionSix.orthogonalFormCongruence_val_of_inverse _ _ _ _ _ _
    (congrArg Subtype.val (inv_mul_cancel (element B hs hi))) X

/-- Coordinates on the complexification of the original real Lie algebra. -/
def coordinates (B : MR) (hs : B.transpose = B) (hi : B * B = 1) :
    (ℂ ⊗[ℝ] spR) ≃ₗ⁅ℂ⁆ spC :=
  symplecticComplexification.trans (lieCoordinates B hs hi)

def cartan (B : MR) (hs : B.transpose = B) (hi : B * B = 1) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] spR) :=
  (complexSymplecticDiagonalCartan I).comap (coordinates B hs hi).toLieHom

theorem coordinates_real_matrix (X : spR) :
    (coordinates B hs hi ((1 : ℂ) ⊗ₜ[ℝ] X)).val =
      ((element B hs hi)⁻¹).val * X.val.map φ * (element B hs hi).val := by
  change (lieCoordinates B hs hi (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] X))).val = _
  rw [symplecticComplexification_tmul, one_smul, lieCoordinates_matrix]
  rfl

theorem coordinates_tmul_matrix (z : ℂ) (X : spR) :
    (coordinates B hs hi (z ⊗ₜ[ℝ] X)).val =
      z • (((element B hs hi)⁻¹).val * X.val.map φ * (element B hs hi).val) := by
  change (lieCoordinates B hs hi (symplecticComplexification (z ⊗ₜ[ℝ] X))).val = _
  rw [symplecticComplexification_tmul, map_smul]
  change z • (lieCoordinates B hs hi (symplecticRealInclusion X)).val = _
  rw [lieCoordinates_matrix]
  rfl

instance cartan_isLieAbelian : IsLieAbelian (cartan B hs hi) := ⟨by
  intro X Y
  apply Subtype.ext
  apply (coordinates B hs hi).injective
  change coordinates B hs hi ⁅X.val, Y.val⁆ = coordinates B hs hi (0 : ℂ ⊗[ℝ] spR)
  rw [(coordinates B hs hi).map_lie, map_zero]
  exact Subtype.ext (SectionFour.matrix_lie_eq_zero_of_isDiag X.property Y.property)⟩

/-- The constructed common subalgebra is a Cartan subalgebra of the
complexification of the original real symplectic Lie algebra. -/
instance cartan_isCartan : (cartan B hs hi).IsCartanSubalgebra := by
  let e := coordinates B hs hi
  let a := complexSymplecticDiagonalCartan I
  letI : a.IsCartanSubalgebra := complexSymplecticDiagonalCartan_isCartan I
  refine ⟨inferInstance, le_antisymm ?_ (cartan B hs hi).le_normalizer⟩
  intro X hX
  have he : e X ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro Y hY
    have hy : e.symm Y ∈ cartan B hs hi := by
      change e (e.symm Y) ∈ a
      simpa only [e.apply_symm_apply] using hY
    have hz := ((cartan B hs hi).mem_normalizer_iff X).mp hX (e.symm Y) hy
    change e ⁅X, e.symm Y⁆ ∈ a at hz
    rwa [e.map_lie, e.apply_symm_apply] at hz
  change e X ∈ a
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at he

end ClassicalFPP.MixedCartanCoordinates
