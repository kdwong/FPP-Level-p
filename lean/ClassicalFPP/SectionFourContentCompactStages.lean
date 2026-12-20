import ClassicalFPP.SectionFourCompactLeviCentralizer
import ClassicalFPP.SectionFourCompactLeviComplexification
import ClassicalFPP.ProductCoordinateTangent

noncomputable section

open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (n : ℕ) (c d : Fin n → ℝ)
  (hcd : ∀ i j, c i = c j → d i = d j)

include hcd

/-- The original compact Levi for the finer signed levels preserves every
form constant on those levels. This holds over its actual real coordinate
Hopf algebra, before passing to points or complexifying. -/
theorem compactLeviGenericFullMatrix_preserves_coarserForm :
    let M := compactLeviGenericFullMatrix n c
    let D := (compactLeviSignedForm n d).map (algebraMap ℝ (compactLeviCoordinateAlgebra n c))
    M * D * M.transpose = D := by
  let L := compactLeviCoordinateAlgebra n c
  let M := compactLeviGenericFullMatrix n c
  let s : Fin (n + n) → ℝ := fun i ↦ Sum.elim d d (finSumFinEquiv.symm i)
  have hO : M.transpose * M = 1 := by
    apply (toSymplecticBlocks n L).injective
    rw [map_mul, map_one]
    exact compactLeviGenericMatrix_orthogonal n c
  apply (orthogonal_preserves_form_iff_commute M _ hO).mpr
  apply (commute_iff_eq _ _).mpr
  rw [compactLeviSignedForm, Matrix.diagonal_map (map_zero _)]
  change M * Matrix.diagonal (fun i ↦ algebraMap ℝ L (s i)) =
    Matrix.diagonal (fun i ↦ algebraMap ℝ L (s i)) * M
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : s i = s j
  · rw [hij]
    exact mul_comm _ _
  · have hc : Sum.elim c c (finSumFinEquiv.symm i) ≠
        Sum.elim c c (finSumFinEquiv.symm j) := by
      intro he
      apply hij
      change Sum.elim d d (finSumFinEquiv.symm i) = Sum.elim d d (finSumFinEquiv.symm j)
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
        simp only [hi, hj, Sum.elim_inl, Sum.elim_inr] at he ⊢ <;> exact hcd _ _ he
    have hz := compactLeviGenericMatrix_entry_eq_zero n c
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) hc
    have he : M i j = 0 := by
      change M (finSumFinEquiv (finSumFinEquiv.symm i))
        (finSumFinEquiv (finSumFinEquiv.symm j)) = 0 at hz
      simpa only [Equiv.apply_symm_apply] using hz
    rw [he]
    simp

/-- Refining the original signed-level partition enlarges the defining
Hopf ideal of the original compact Levi. -/
theorem compactLeviHopfIdeal_coarsening_le :
    compactLeviHopfIdeal n d ≤ compactLeviHopfIdeal n c := by
  apply sup_le le_sup_left
  apply TauCeti.HopfIdeal.toIdeal_le_toIdeal.mp
  change (bilinearStabilizerHopfIdeal (compactLeviSignedForm n d)).toIdeal ≤
    (compactLeviHopfIdeal n c).toIdeal
  rw [← CommHopfAlgCat.mkQuotient_ker (coordinateHopfAlgebra ℝ (n + n))
    (compactLeviHopfIdeal n c)]
  apply CommHopfAlgCat.toIdeal_le_ker_of_mkQuotient_comp
    (g := bilinearStabilizerLift (compactLeviSignedForm n d) (compactLeviQuotient n c)
      (compactLeviGenericFullMatrix_preserves_coarserForm n c d hcd))
  unfold bilinearStabilizerLift
  exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The genuine real compact-group restriction between the original
coarser and finer signed-content Levis. -/
def contentCompactStagesRestriction :
    compactLeviCoordinateAlgebra n d ⟶ compactLeviCoordinateAlgebra n c :=
  CommHopfAlgCat.quotientMapOfLe (coordinateHopfAlgebra ℝ (n + n))
    (compactLeviHopfIdeal_coarsening_le n c d hcd)

theorem contentCompactStagesRestriction_surjective :
    Function.Surjective (contentCompactStagesRestriction n c d hcd).hom :=
  CommHopfAlgCat.quotientMapOfLe_surjective _ (compactLeviHopfIdeal_coarsening_le n c d hcd)

/-- Both restrictions are the original quotient map on defining coordinates. -/
theorem contentCompactStagesRestriction_comp :
    compactLeviRestriction n d ≫ contentCompactStagesRestriction n c d hcd =
      compactLeviRestriction n c :=
  CommHopfAlgCat.quotientMapOfLe_comp _ le_sup_left (compactLeviHopfIdeal_coarsening_le n c d hcd)

/-- Complexification of the actual real compact restriction. -/
def contentCompactComplexStagesRestriction :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d) →ₐc[ℂ]
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    (contentCompactStagesRestriction n c d hcd).hom

theorem contentCompactComplexStagesRestriction_comp :
    (contentCompactComplexStagesRestriction n c d hcd).comp (compactLeviComplexRestriction n d) =
      compactLeviComplexRestriction n c := by
  apply BialgHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul z x =>
    change z ⊗ₜ[ℝ] (contentCompactStagesRestriction n c d hcd).hom
        ((compactLeviRestriction n d).hom x) = z ⊗ₜ[ℝ] (compactLeviRestriction n c).hom x
    exact congrArg (fun y ↦ z ⊗ₜ[ℝ] y)
      (congrArg (fun f ↦ f.hom x) (contentCompactStagesRestriction_comp n c d hcd))

theorem contentCompactStages_tangent_comp :
    (coordinateTangentMap (compactLeviComplexRestriction n d)).comp
      (coordinateTangentMap (contentCompactComplexStagesRestriction n c d hcd)) =
        coordinateTangentMap (compactLeviComplexRestriction n c) :=
  (coordinateTangentMap_comp _ _).symm.trans
    (congrArg coordinateTangentMap (contentCompactComplexStagesRestriction_comp n c d hcd))

end ClassicalFPP.SectionFour
