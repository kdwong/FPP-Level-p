import ClassicalFPP.SectionFiveQuaternionicCompactLeviEvaluation
import ClassicalFPP.SectionFiveQuaternionicProductDefining
import ClassicalFPP.ProductCoordinateTensor

/-! Evaluation of the compact quaternionic product on two general-linear Levi blocks. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ) {S : Type} [CommRing S] [Algebra ℂ S]
  (g : Matrix.symplecticGroup (Fin p) S) (h : Matrix.symplecticGroup (Fin q) S)

/-- The product of the two symplectic Levi evaluations. -/
def quaternionicCompactProductComplexEval :
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] S :=
  (Algebra.TensorProduct.lift (quaternionicCompactComplexEval p g)
    (quaternionicCompactComplexEval q h) (fun _ _ ↦ Commute.all _ _)).comp
      (productCoordinateTensorEquiv (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).symm.toAlgHom

theorem quaternionicCompactProductComplexEval_left :
    (quaternionicCompactProductComplexEval p q g h).comp
      (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
      quaternionicCompactComplexEval p g := by
  apply AlgHom.ext
  intro x
  let Γ := productCoordinateTensorEquiv
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)
  have hx : Γ (x ⊗ₜ[ℂ] 1) =
      productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q) x :=
    productCoordinateTensorEquiv_inl _ _ x
  change (quaternionicCompactProductComplexEval p q g h)
    (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
      (quaternionicCompactCoordinateAlgebra q) x) = _
  rw [← hx]
  simp [quaternionicCompactProductComplexEval, Γ]

theorem quaternionicCompactProductComplexEval_right :
    (quaternionicCompactProductComplexEval p q g h).comp
      (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
      quaternionicCompactComplexEval q h := by
  apply AlgHom.ext
  intro y
  let Γ := productCoordinateTensorEquiv
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)
  have hy : Γ (1 ⊗ₜ[ℂ] y) =
      productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q) y :=
    productCoordinateTensorEquiv_inr _ _ y
  change (quaternionicCompactProductComplexEval p q g h)
    (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
      (quaternionicCompactCoordinateAlgebra q) y) = _
  rw [← hy]
  simp [quaternionicCompactProductComplexEval, Γ]

/-- In compact-factor order the defining matrix evaluates to the two symplectic Levi matrices. -/
theorem quaternionicCompactProductComplexEval_blocks :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
      ((quaternionicCompactProductMatrix p q).map (quaternionicCompactProductComplexEval p q g h)) =
      Matrix.fromBlocks (g.val) 0 0 (h.val) := by
  let f := quaternionicCompactProductComplexEval p q g h
  have hp : toSymplecticBlocks p S
      ((quaternionicCompactUniversal p).val.map
        (f.toLinearMap.comp
          (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap)) =
      g.val := by
    change toSymplecticBlocks p S
      ((quaternionicCompactUniversal p).val.map
        (f.comp (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toAlgHom)) = _
    rw [quaternionicCompactProductComplexEval_left p q g h]
    exact quaternionicCompactComplexEval_matrix p _
  have hq : toSymplecticBlocks q S
      ((quaternionicCompactUniversal q).val.map
        (f.toLinearMap.comp
          (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)).toCoalgHom.toLinearMap)) =
      h.val := by
    change toSymplecticBlocks q S
      ((quaternionicCompactUniversal q).val.map
        (f.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q)).toAlgHom)) = _
    rw [quaternionicCompactProductComplexEval_right p q g h]
    exact quaternionicCompactComplexEval_matrix q _
  have hm := quaternionicCompactProductMatrix_blocks p q f.toLinearMap
  change quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
    ((quaternionicCompactProductMatrix p q).map f) = _ at hm
  rw [hp, hq] at hm
  exact hm

variable (p q : ℕ) {S : Type} [CommRing S] [Algebra ℂ S]
  (g : Matrix.GeneralLinearGroup (Fin p) S) (h : Matrix.GeneralLinearGroup (Fin q) S)

/-- The original general-linear Levi evaluation is a specialization of
full symplectic product evaluation. -/
def quaternionicCompactProductLeviEval :
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] S :=
  quaternionicCompactProductComplexEval p q
    ⟨scalarSymplecticLeviMatrix g, scalarSymplecticLeviMatrix_mem g⟩
    ⟨scalarSymplecticLeviMatrix h, scalarSymplecticLeviMatrix_mem h⟩

theorem quaternionicCompactProductLeviEval_left :
    (quaternionicCompactProductLeviEval p q g h).comp
      (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
      quaternionicCompactLeviComplexEval p g :=
  quaternionicCompactProductComplexEval_left p q _ _

theorem quaternionicCompactProductLeviEval_right :
    (quaternionicCompactProductLeviEval p q g h).comp
      (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
      quaternionicCompactLeviComplexEval q h :=
  quaternionicCompactProductComplexEval_right p q _ _

theorem quaternionicCompactProductLeviEval_blocks :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
      ((quaternionicCompactProductMatrix p q).map (quaternionicCompactProductLeviEval p q g h)) =
      Matrix.fromBlocks (scalarSymplecticLeviMatrix g) 0 0 (scalarSymplecticLeviMatrix h) :=
  quaternionicCompactProductComplexEval_blocks p q _ _

/-- In ambient symplectic order, the upper blocks are the prescribed two general-linear matrices. -/
theorem quaternionicCompactProductLeviEval_matrix :
    (quaternionicCompactProductMatrix p q).map (quaternionicCompactProductLeviEval p q g h) =
      Matrix.fromBlocks (Matrix.fromBlocks g.val 0 0 h.val) 0 0
        (Matrix.fromBlocks (g⁻¹).val 0 0 (h⁻¹).val).transpose := by
  let E := quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
  apply E.injective
  rw [quaternionicCompactProductLeviEval_blocks p q g h]
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [E, quaternionicCompactBlockCoordinatesRing, scalarSymplecticLeviMatrix,
      Matrix.fromBlocks]

end ClassicalFPP.SectionFive
