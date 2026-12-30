import ClassicalFPP.SectionFourLemma47PlanePair
import ClassicalFPP.SectionFourLemma47ResidualPair
import ClassicalFPP.PairRationalTensor

/-! Pointwise compact actions of the split inducing factors. -/

noncomputable section

open CategoryTheory Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w

private local instance : LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp

/-- On compact points the plane module acts through the original
orthogonal projection, including its determinant-minus-one component. -/
theorem lemma47SplitDiscretePlaneModule_atPoint
    (j : J) (f : I j ≃ Fin 2) (k : ℕ) (hk : 0 < k)
    (p : B →ₐ[ℂ] ℂ) (v : planeDiscreteCarrier) :
    atPoint p (lemma47SplitDiscretePlaneModule I e d hd he j f k hk).coaction v =
      atPoint (p.comp (lemma47SplitPlaneCoordinate I e d hd he j f).toAlgHom)
        (planeDiscreteRationalModule k hk).coaction v :=
  projectedModule_atPoint planeRationalPair (lemma47SplitLeviPair w)
    (lemma47SplitPlaneCoordinate I e d hd he j f)
    (lemma47SplitDerivedPlaneProjection I e d hd he j f)
    (lemma47SplitDerivedPlaneProjection_inclusion I e d hd he j f)
    (lemma47SplitDerivedPlaneProjection_adjoint I e d hd he j f)
    (planeDiscreteRationalModule k hk) p v

private theorem map_planeIsotropicConjugation {C : Type} [CommRing C] [Algebra ℂ C]
    (p : C →ₐ[ℂ] ℂ) (X : Matrix (Fin 2) (Fin 2) C) :
    (planeIsotropicChangeInverse.map (algebraMap ℂ C) * X *
      planeIsotropicChange.map (algebraMap ℂ C)).map p =
      planeIsotropicChangeInverse * X.map p * planeIsotropicChange := by
  have h (M : Matrix (Fin 2) (Fin 2) ℂ) : (M.map (algebraMap ℂ C)).map p = M := by
    ext i j
    exact p.commutes (M i j)
  rw [Matrix.map_mul, Matrix.map_mul, h, h]

/-- The evaluated plane projection is the change of axes of the
corresponding orthogonal block in the ambient compact subgroup. -/
theorem lemma47SplitPlaneCoordinate_point (j : J) (f : I j ≃ Fin 2) (p : B →ₐ[ℂ] ℂ) :
    planeOrthogonalGenericMatrix.map (p.comp (lemma47SplitPlaneCoordinate I e d hd he j f).toAlgHom) =
      planeIsotropicChangeInverse * Matrix.reindex f f ((lemma47SplitPositiveCoefficients I e d hd he j).map p) *
        planeIsotropicChange := by
  let φ := lemma47SplitPlaneCoordinate I e d hd he j f
  let X := lemma47SplitPositiveCoefficients I e d hd he j
  have hφ : planeOrthogonalGenericMatrix.map φ.toAlgHom =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) * Matrix.reindex f f X *
        planeIsotropicChange.map (algebraMap ℂ B) :=
    lemma47SplitPlaneCoordinate_matrix I e d hd he j f
  change (planeOrthogonalGenericMatrix.map φ.toAlgHom).map p = _
  refine (congrArg (fun M : Matrix (Fin 2) (Fin 2) B ↦ M.map p) hφ).trans ?_
  rw [map_planeIsotropicConjugation]
  rfl

/-- On compact points the residual module acts through the original
symplectic compact projection. -/
theorem lemma47SplitResidualModule_atPoint (f : Z ≃ Fin m)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (p : B →ₐ[ℂ] ℂ) (v : H.V) :
    atPoint p (lemma47SplitResidualModule I e d hd he f H).coaction v =
      atPoint (p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom) H.coaction v :=
  projectedModule_atPoint (originalSymplecticCartanPair m).pairCoordinates (lemma47SplitLeviPair w)
    (lemma47SplitResidualCoordinate I e d hd he f)
    (lemma47SplitResidualOriginalLieProjection I e d hd f)
    (lemma47SplitResidualOriginalLieProjection_inclusion I e d hd he f)
    (lemma47SplitResidualOriginalLieProjection_adjoint I e d hd he f) H p v

/-- On each line the compact action is the prescribed power of its sign. -/
theorem lemma47SplitLineParity_atPoint (j : J) [Unique (I j)]
    (a : ℕ) (p : B →ₐ[ℂ] ℂ) (v : ℂ) :
    let X := pairCharacterTwist (lemma47SplitLineParity I e d hd he j a)
      (Representations.trivialCoefficients (lemma47SplitLeviPair w) (ModuleCat.of ℂ ℂ))
    let s := ((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.2 j).val default default
    atPoint p X.coaction v = s ^ a • v := by
  dsimp only
  rw [pairCharacterTwist_atPoint,Representations.trivialCoefficients_atPoint]
  change p (lemma47SplitLineSign I e d hd he j ^ a) • v = _
  rw [map_pow,lemma47SplitLineSign_point I e d hd he j p]

omit [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] in
/-- The evaluated compact action on a pure tensor is the tensor of
the evaluated actions of the two factors. -/
theorem lemma47SplitTensorProduct_atPoint (X Y : Representations (lemma47SplitLeviPair w))
    (p : B →ₐ[ℂ] ℂ) (v : X.V) (u : Y.V) :
    atPoint p (X.rationalTensorProduct Y).coaction (v ⊗ₜ[ℂ] u) =
      atPoint p X.coaction v ⊗ₜ[ℂ] atPoint p Y.coaction u :=
  by
    rw [Representations.rationalTensorProduct_coaction]
    exact atPoint_tensor p X.coaction Y.coaction v u

end ClassicalFPP.SectionFour
