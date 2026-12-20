import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourLemma47UniversalCompactFactors

/-! Algebra maps from the compact factor coordinate algebras. -/

noncomputable section

open scoped TensorProduct
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option Elab.async false

namespace ClassicalFPP.SectionFour

open RealPlane
open RationalComodule

/-- The compact coordinate algebra of one enlarged factor, with `none`
labeling the residual factor. -/
def lemma47SplitFactorAlgebra (m : ℕ) {R j b : ℕ} : Option (Lemma47SplitBlock R j b) → CommAlgCat ℂ
  | .none => CommAlgCat.of ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m)
  | .some (.inl _) => CommAlgCat.of ℂ planeOrthogonalCoordinateAlgebra
  | .some (.inr _) => CommAlgCat.of ℂ orthogonalLineCoordinate

theorem lemma47SplitFactorAlgebra_separation {m R j b : ℕ} (i : Option (Lemma47SplitBlock R j b)) :
    AlgebraicPointsSeparate (lemma47SplitFactorAlgebra m i) :=
  match i with
  | .none => compactCoordinateAlgebraicPointsSeparate m
  | .some (.inl _) => planeOrthogonalAlgebraicPointsSeparate
  | .some (.inr _) => orthogonalLinePointsSeparate

/-- The tensor product of the enlarged compact factor algebras. -/
def lemma47SplitFactorTensorAlgebra (m R j b : ℕ) : CommAlgCat ℂ :=
  finiteCoordinateTensor (Fintype.card (Option (Lemma47SplitBlock R j b)))
    (fun i ↦ lemma47SplitFactorAlgebra m ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))).symm i))

/-- Inclusion of an enlarged factor coordinate algebra in the tensor product. -/
def lemma47SplitFactorInclusion {m R j b : ℕ} (i : Option (Lemma47SplitBlock R j b)) :
    lemma47SplitFactorAlgebra m i →ₐ[ℂ] lemma47SplitFactorTensorAlgebra m R j b :=
  ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))).symm_apply_apply i) ▸
    finiteCoordinateTensorInclusion (Fintype.card (Option (Lemma47SplitBlock R j b)))
      (fun l ↦ lemma47SplitFactorAlgebra m ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))).symm l))
      ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))) i)

variable {n m R j b : ℕ}
  (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

/-- Restriction of the residual compact factor coordinates to the split stabilizer. -/
def lemma47ResidualAlgebraMap :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) :=
  (lemma47SplitResidualCoordinate (n := n) (m := m) (Z := Fin m) (J := Lemma47SplitBlock R j b)
    (@lemma47SplitBlockAxes R j b) e d hd he (Equiv.refl (Fin m))).toAlgHom

/-- Restriction of a plane's isotropic compact coordinates to the split stabilizer. -/
def lemma47PlaneAlgebraMap (i : Fin R) :
    planeOrthogonalCoordinateAlgebra →ₐ[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) :=
  (lemma47SplitPlaneCoordinate (n := n) (Z := Fin m) (J := Lemma47SplitBlock R j b)
    (@lemma47SplitBlockAxes R j b) e d hd he (.inl i) (Equiv.refl (Fin 2))).toAlgHom

/-- Restriction of a line's two sign coordinates to the split stabilizer. -/
def lemma47LineAlgebraMap (i : Fin j ⊕ Fin b) :
    orthogonalLineCoordinate →ₐ[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) :=
  orthogonalLineCoordinateEval
    (lemma47SplitLineSign (n := n) (Z := Fin m) (J := Lemma47SplitBlock R j b)
      (@lemma47SplitBlockAxes R j b) e d hd he (.inr i) : _)
    (lemma47SplitLineSign_square (n := n) (Z := Fin m) (J := Lemma47SplitBlock R j b)
      (@lemma47SplitBlockAxes R j b) e d hd he (.inr i))

theorem lemma47ResidualAlgebraMap_matrix :
    (compactComplexDefiningMatrix m).map (lemma47ResidualAlgebraMap e d hd he) =
      lemma47SplitResidualCoefficients (Z := Fin m) (J := Lemma47SplitBlock R j b)
        (@lemma47SplitBlockAxes R j b) e d hd he := by
  have h := lemma47SplitResidualCoordinate_matrix (n := n) (m := m) (Z := Fin m)
    (J := Lemma47SplitBlock R j b) (@lemma47SplitBlockAxes R j b) e d hd he (Equiv.refl (Fin m))
  have heq : symplecticCoordinateReindex (Equiv.refl (Fin m))
      (lemma47SplitResidualCoefficients (Z := Fin m) (J := Lemma47SplitBlock R j b)
        (@lemma47SplitBlockAxes R j b) e d hd he) =
      lemma47SplitResidualCoefficients (Z := Fin m) (J := Lemma47SplitBlock R j b)
        (@lemma47SplitBlockAxes R j b) e d hd he := by
    apply Matrix.ext
    rintro (u | u) (v | v) <;> rfl
  exact h.trans heq

theorem lemma47PlaneAlgebraMap_matrix (i : Fin R) :
    let B := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
    planeOrthogonalGenericMatrix.map (lemma47PlaneAlgebraMap e d hd he i) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) *
        lemma47SplitPositiveCoefficients (Z := Fin m) (J := Lemma47SplitBlock R j b)
          (@lemma47SplitBlockAxes R j b) e d hd he (.inl i) *
        planeIsotropicChange.map (algebraMap ℂ B) :=
  lemma47SplitPlaneCoordinate_matrix (Z := Fin m) (J := Lemma47SplitBlock R j b)
    (@lemma47SplitBlockAxes R j b) e d hd he (.inl i) (Equiv.refl (Fin 2))

theorem lemma47LineAlgebraMap_sign (i : Fin j ⊕ Fin b) :
    (lemma47LineAlgebraMap e d hd he i) orthogonalLineGenericSign =
      lemma47SplitPositiveCoefficients (Z := Fin m) (J := Lemma47SplitBlock R j b)
        (@lemma47SplitBlockAxes R j b) e d hd he (.inr i) 0 0 :=
  orthogonalLineCoordinateEval_sign _ _

/-- The coordinate restriction for an individual enlarged factor. -/
def lemma47SplitFactorRestriction : (i : Option (Lemma47SplitBlock R j b)) →
    lemma47SplitFactorAlgebra m i →ₐ[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d))
  | .none => lemma47ResidualAlgebraMap e d hd he
  | .some (.inl i) => lemma47PlaneAlgebraMap e d hd he i
  | .some (.inr i) => lemma47LineAlgebraMap e d hd he i

/-- The algebra map induced by simultaneous restriction of all factor coordinates. -/
def lemma47SplitTensorAlgebraMap :
    lemma47SplitFactorTensorAlgebra m R j b →ₐ[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) :=
  finiteCoordinateTensorLift (Fintype.card (Option (Lemma47SplitBlock R j b)))
    (fun i ↦ lemma47SplitFactorAlgebra m ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))).symm i))
    (fun i ↦ lemma47SplitFactorRestriction e d hd he ((Fintype.equivFin (Option (Lemma47SplitBlock R j b))).symm i))

theorem lemma47SplitTensorAlgebraMap_comp (i : Option (Lemma47SplitBlock R j b)) :
    (lemma47SplitTensorAlgebraMap e d hd he).comp (lemma47SplitFactorInclusion i (m := m)) =
      lemma47SplitFactorRestriction e d hd he i := by
  let q := Fintype.equivFin (Option (Lemma47SplitBlock R j b))
  let N := Fintype.card (Option (Lemma47SplitBlock R j b))
  let F (j₀ : Fin N) := lemma47SplitFactorAlgebra m (q.symm j₀)
  let C := lemma47SplitFactorRestriction e d hd he
  let u := q i
  have h (a : Option (Lemma47SplitBlock R j b)) (ha : q.symm u = a) :
      (finiteCoordinateTensorLift N F (fun l ↦ C (q.symm l))).comp
        (ha ▸ finiteCoordinateTensorInclusion N F u) = C a := by
    subst a
    exact finiteCoordinateTensorLift_inclusion N F (fun l ↦ C (q.symm l)) u
  exact h i (q.symm_apply_apply i)

end ClassicalFPP.SectionFour
