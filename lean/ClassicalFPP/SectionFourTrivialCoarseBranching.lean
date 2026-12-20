import ClassicalFPP.SectionFourLemma47MatrixBlockPoints

/-! Restriction from coarsened to original compact block coordinates. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  (label : Fin n → J) (φ : J → L)

private theorem matrixBlockPoints_range_coarsening (g : matrixBlockPoints label) :
    ∃ h : matrixBlockPoints (φ ∘ label),
      matrixBlockPointsEmbedding (φ ∘ label) h = matrixBlockPointsEmbedding label g := by
  have hmem (x : matrixBlockPoints label) :
      (matrixBlockPointsEmbedding label x).val ∈ matrixBlockLie (φ ∘ label) := by
    intro i j hij
    rw [matrixBlockPointsEmbedding_apply, dif_neg (fun h ↦ hij (congrArg φ h))]
  apply matrixBlockPointsEmbedding_of_supported (φ ∘ label) _ (hmem g)
  rw [← map_inv]
  exact hmem g⁻¹

/-- A fine compact block group maps into its coarsening by preserving
its original matrix in the ambient complex general linear group. -/
def matrixBlockPoints_coarsening : matrixBlockPoints label →* matrixBlockPoints (φ ∘ label) where
  toFun g := (matrixBlockPoints_range_coarsening label φ g).choose
  map_one' := (matrixBlockPointsEmbedding_injective (φ ∘ label)) (by
    rw [(matrixBlockPoints_range_coarsening label φ 1).choose_spec, map_one, map_one])
  map_mul' g h := (matrixBlockPointsEmbedding_injective (φ ∘ label)) (by
    rw [(matrixBlockPoints_range_coarsening label φ (g * h)).choose_spec, map_mul, map_mul,
      (matrixBlockPoints_range_coarsening label φ g).choose_spec,
      (matrixBlockPoints_range_coarsening label φ h).choose_spec])

@[simp]
theorem matrixBlockPoints_coarsening_embedding (g : matrixBlockPoints label) :
    matrixBlockPointsEmbedding (φ ∘ label) (matrixBlockPoints_coarsening label φ g) =
      matrixBlockPointsEmbedding label g :=
  (matrixBlockPoints_range_coarsening label φ g).choose_spec

/-- The original compact action restricts along the actual inclusion of
fine block matrices into coarse block matrices. -/
theorem matrixBlockPointRepresentation_coarsening {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V) :
    (matrixBlockPointRepresentation (φ ∘ label) c).comp (matrixBlockPoints_coarsening label φ) =
      matrixBlockPointRepresentation label c := by
  ext g v
  change (pointRepresentation c) (lemma47NativePointOfMatrixHom n
    (matrixBlockPointsEmbedding (φ ∘ label) (matrixBlockPoints_coarsening label φ g))) v =
      (pointRepresentation c) (lemma47NativePointOfMatrixHom n (matrixBlockPointsEmbedding label g)) v
  rw [matrixBlockPoints_coarsening_embedding]

/-- A coarse compact block subspace is a fine compact block subspace
on exactly the same vectors. -/
def matrixBlockSubrepresentation_refine {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (U : Subrepresentation (matrixBlockPointRepresentation (φ ∘ label) c)) :
    Subrepresentation (matrixBlockPointRepresentation label c) where
  toSubmodule := U.toSubmodule
  apply_mem_toSubmodule g v hv := by
    rw [← matrixBlockPointRepresentation_coarsening label φ c]
    exact U.apply_mem_toSubmodule (matrixBlockPoints_coarsening label φ g) hv

end ClassicalFPP.SectionFour
