import ClassicalFPP.SectionFourLemma47FactorCompactAction
import ClassicalFPP.SectionFourSplitDeterminantExponents

/-! Neither the compact blocks nor their derived actions depend on
the positive regular grading of the inducing blocks. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 120000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a

theorem same_split_matrices {x y : Fin n → ℝ}
    (p : B x →ₐ[ℂ] ℂ) (q : B y →ₐ[ℂ] ℂ)
    (h : p.comp (res x).toAlgHom = q.comp (res y).toAlgHom) :
    (lemma47SplitCompactPointsEquiv x p).val = (lemma47SplitCompactPointsEquiv y q).val := by
  exact congrArg (fun r : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ ↦
    (compactComplexDefiningMatrix n).map r) h

variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (u : Lemma47SplitBlock R j b → ℝ) (hu : ∀ i, 0 < u i) (hf : Function.Injective u)

local notation "x" => lemma47SplitAxis I e d
local notation "y" => lemma47SplitAxis I e u
local notation "pts" => lemma47SplitCompactBlockPointsEquiv I e

open RealPlane Langlands.ClassicalAndExceptionalGroups

include hd he hu hf

theorem reordered_positive_block
    (p : B x →ₐ[ℂ] ℂ) (q : B y →ₐ[ℂ] ℂ)
    (h : (lemma47SplitCompactPointsEquiv x p).val = (lemma47SplitCompactPointsEquiv y q).val) (i : J) :
    ((pts d hd he p).val.2 i).val = ((pts u hu hf q).val.2 i).val := by
  rw [lemma47SplitCompactBlockPointsEquiv_positive_matrix,
    lemma47SplitCompactBlockPointsEquiv_positive_matrix, h]

theorem reordered_residual_point
    (p : B x →ₐ[ℂ] ℂ) (q : B y →ₐ[ℂ] ℂ)
    (h : (lemma47SplitCompactPointsEquiv x p).val = (lemma47SplitCompactPointsEquiv y q).val) :
    p.comp (lemma47SplitResidualCoordinate I e d hd he (Equiv.refl (Fin m))).toAlgHom =
    q.comp (lemma47SplitResidualCoordinate I e u hu hf (Equiv.refl (Fin m))).toAlgHom := by
  apply compactComplexCoordinate_ext
  rw [lemma47SplitResidualCoordinate_point, lemma47SplitResidualCoordinate_point,
    lemma47SplitCompactBlockPointsEquiv_residual_matrix,
    lemma47SplitCompactBlockPointsEquiv_residual_matrix, h]

theorem reordered_plane_point
    (p : B x →ₐ[ℂ] ℂ) (q : B y →ₐ[ℂ] ℂ)
    (h : (lemma47SplitCompactPointsEquiv x p).val = (lemma47SplitCompactPointsEquiv y q).val) (i : Fin R) :
    p.comp (lemma47SplitPlaneCoordinate I e d hd he (.inl i) (Equiv.refl (Fin 2))).toAlgHom =
    q.comp (lemma47SplitPlaneCoordinate I e u hu hf (.inl i) (Equiv.refl (Fin 2))).toAlgHom := by
  apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
  let v := Equiv.refl (Fin 2)
  exact (lemma47SplitPlaneCoordinate_point I e d hd he (.inl i) v p).trans
    ((congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ planeIsotropicChangeInverse *
      Matrix.reindex v v M * planeIsotropicChange)
        ((lemma47SplitPositiveCoefficients_map I e d hd he p (.inl i)).trans
         ((reordered_positive_block e d hd he u hu hf p q h (.inl i)).trans
          (lemma47SplitPositiveCoefficients_map I e u hu hf q (.inl i)).symm))).trans
       (lemma47SplitPlaneCoordinate_point I e u hu hf (.inl i) v q).symm)

theorem reordered_line_plane_lie
    (Y : lemma47OriginalSplitLeviLie n y) (X : lemma47OriginalSplitLeviLie n x)
    (hYX : Y.val = X.val) (i : J) :
    lemma47SplitPositiveLieProjection I e u hu hf i Y =
      lemma47SplitPositiveLieProjection I e d hd he i X := by
  ext a b
  exact congrArg (fun Z ↦ (symplecticComplexification («I» := Fin n) Z).val
    (.inl (e (.inr ⟨i,a⟩))) (.inl (e (.inr ⟨i,b⟩)))) hYX

omit he hf in
theorem reordered_residual_lie
    (Y : lemma47OriginalSplitLeviLie n y) (X : lemma47OriginalSplitLeviLie n x)
    (hYX : Y.val = X.val) :
    lemma47SplitResidualLieProjection I e u hu Y =
      lemma47SplitResidualLieProjection I e d hd X := by
  apply Subtype.ext
  ext a b
  let g : Fin m ⊕ Fin m → Fin n ⊕ Fin n :=
    Sum.map (fun i ↦ e (.inl i)) (fun i ↦ e (.inl i))
  have h := congrArg (fun Z ↦ (symplecticComplexification («I» := Fin n) Z).val (g a) (g b)) hYX
  cases a <;> cases b <;> exact h

end ClassicalFPP.SectionFour
