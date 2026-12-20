import ClassicalFPP.SectionFourLemma47CompactCoefficients
import ClassicalFPP.CompactCoordinateFromMatrix

/-! The compact coordinate map of the residual symplectic factor. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n m : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (f : Z ≃ Fin m)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "X" => lemma47SplitResidualCoefficients I e d hd he
local notation "Y" => symplecticCoordinateReindex (S := B) f (X)
local notation "Δ" => Bialgebra.comulAlgHom ℂ B
local notation "ε" => Bialgebra.counitAlgHom ℂ B
local notation "l" => (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] B)
local notation "r" => (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] B ⊗[ℂ] B)

private theorem residual_symplectic : Y ∈ Matrix.symplecticGroup (Fin m) B :=
  (symplecticCoordinateReindex_mem_iff f (X)).mpr
    ((lemma47SplitCompactBlockPointsEquiv I e d hd he (AlgHom.id ℂ B)).val.1.property)

private theorem residual_orthogonal : (Y).transpose * (Y) = 1 := by
  let F := symplecticCoordinateReindex (S := B) f
  have h : (X).transpose * (X) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he (AlgHom.id ℂ B)).property.1)
  exact (map_mul F (X).transpose (X)).symm.trans ((congrArg F h).trans (map_one F))

private theorem residual_comul : (Y).map (Δ) = (Y).map (l) * (Y).map (r) := by
  let F := symplecticCoordinateReindex (S := B ⊗[ℂ] B) f
  exact (congrArg F (lemma47SplitResidualCoefficients_comul I e d hd he)).trans (map_mul F _ _)

private theorem residual_counit : (Y).map (ε) = 1 := by
  let F := symplecticCoordinateReindex (S := ℂ) f
  have h := congrArg F (lemma47SplitResidualCoefficients_counit I e d hd he)
  rw [map_one] at h
  exact h

/-- The compact projection to the residual symplectic factor over the
full rational compact stabilizer. -/
def lemma47SplitResidualCoordinate :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐc[ℂ] B :=
  compactComplexCoordinateOfMatrix m (Y)
    (residual_symplectic I e d hd he f) (residual_orthogonal I e d hd he f)
    (residual_counit I e d hd he f) (residual_comul I e d hd he f)

theorem lemma47SplitResidualCoordinate_matrix :
    (compactComplexDefiningMatrix m).map (lemma47SplitResidualCoordinate I e d hd he f) = Y :=
  compactComplexCoordinateOfMatrix_matrix m (Y)
    (residual_symplectic I e d hd he f) (residual_orthogonal I e d hd he f)
    (residual_counit I e d hd he f) (residual_comul I e d hd he f)

/-- Evaluation of the residual compact projection gives the
residual block in its original symplectic coordinates. -/
theorem lemma47SplitResidualCoordinate_point {T : Type} [CommRing T] [Algebra ℂ T]
    (p : B →ₐ[ℂ] T) :
    (compactComplexDefiningMatrix m).map
        (p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom) =
      symplecticCoordinateReindex (S := T) f
        (lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.1.val := by
  change ((compactComplexDefiningMatrix m).map
    (p ∘ (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom)) = _
  rw [← Matrix.map_map]
  refine (congrArg (fun Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) B ↦ Q.map p)
    (lemma47SplitResidualCoordinate_matrix I e d hd he f)).trans ?_
  change symplecticCoordinateReindex (S := T) f ((X).map p) = _
  exact congrArg (symplecticCoordinateReindex (S := T) f)
    (lemma47SplitResidualCoefficients_map I e d hd he p)

end ClassicalFPP.SectionFour
