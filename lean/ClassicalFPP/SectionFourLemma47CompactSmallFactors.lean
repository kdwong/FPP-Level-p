import ClassicalFPP.SectionFourLemma47CompactCoefficients
import ClassicalFPP.OrthogonalPlaneCoordinateFromMatrix
import ClassicalFPP.FiniteOrderPairCharacters
import ClassicalFPP.SectionFourLemma47LeviPair

/-! The discrete-plane and sign-line compact coefficients. -/

noncomputable section

open Matrix TauCeti.GeneralLinear
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "X" => lemma47SplitPositiveCoefficients I e d hd he

private theorem splitPositive_comul_entry (j : J) (i k : I j) :
    Coalgebra.comul (R := ℂ) ((X) j i k) = ∑ l, (X) j i l ⊗ₜ[ℂ] (X) j l k := by
  have h := congrArg (fun M : Matrix (I j) (I j) (B ⊗[ℂ] B) ↦ M i k)
    (lemma47SplitPositiveCoefficients_comul I e d hd he j)
  simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

private theorem splitPositive_counit_entry (j : J) (i k : I j) :
    Coalgebra.counit (R := ℂ) ((X) j i k) = if i = k then 1 else 0 := by
  exact congrArg (fun M : Matrix (I j) (I j) ℂ ↦ M i k)
    (lemma47SplitPositiveCoefficients_counit I e d hd he j)

theorem lemma47SplitPositiveCoefficients_orthogonal (j : J) :
    ((X) j).transpose * (X) j = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp
    ((lemma47SplitCompactBlockPointsEquiv I e d hd he (AlgHom.id ℂ B)).property.2 j)

variable (j : J)

private def planeCoefficients (f : I j ≃ Fin 2) : Matrix (Fin 2) (Fin 2) B :=
  Matrix.reindex f f ((X) j)

private theorem planeCoefficients_comul (f : I j ≃ Fin 2) (i k : Fin 2) :
    Coalgebra.comul (R := ℂ) (planeCoefficients I e d hd he j f i k) =
      ∑ l, planeCoefficients I e d hd he j f i l ⊗ₜ[ℂ] planeCoefficients I e d hd he j f l k := by
  change Coalgebra.comul (R := ℂ) ((X) j (f.symm i) (f.symm k)) =
    ∑ l, (X) j (f.symm i) (f.symm l) ⊗ₜ[ℂ] (X) j (f.symm l) (f.symm k)
  rw [splitPositive_comul_entry I e d hd he]
  exact Fintype.sum_equiv f _ _ (fun l ↦ by rw [f.symm_apply_apply])

private theorem planeCoefficients_counit (f : I j ≃ Fin 2) (i k : Fin 2) :
    Coalgebra.counit (R := ℂ) (planeCoefficients I e d hd he j f i k) =
      if i = k then 1 else 0 := by
  change Coalgebra.counit (R := ℂ) ((X) j (f.symm i) (f.symm k)) =
    if i = k then 1 else 0
  rw [splitPositive_counit_entry I e d hd he]
  simp only [Equiv.apply_eq_iff_eq]

private theorem planeCoefficients_orthogonal (f : I j ≃ Fin 2) :
    (planeCoefficients I e d hd he j f).transpose * planeCoefficients I e d hd he j f = 1 := by
  have h := congrArg (Matrix.reindexRingEquiv B f)
    (lemma47SplitPositiveCoefficients_orthogonal I e d hd he j)
  simp only [map_mul, map_one, Matrix.coe_reindexRingEquiv] at h
  rw [← Matrix.transpose_reindex] at h
  exact h

/-- The compact coefficient homomorphism of each discrete plane in the
coordinates of the original discrete-series module. -/
def lemma47SplitPlaneCoordinate (f : I j ≃ Fin 2) :
    planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B :=
  orthogonalPlaneCoordinateOfMatrix (planeCoefficients I e d hd he j f)
    (planeCoefficients_comul I e d hd he j f) (planeCoefficients_counit I e d hd he j f)
    (planeCoefficients_orthogonal I e d hd he j f)

theorem lemma47SplitPlaneCoordinate_matrix (f : I j ≃ Fin 2) :
    planeOrthogonalGenericMatrix.map (lemma47SplitPlaneCoordinate I e d hd he j f) =
      planeIsotropicChangeInverse.map (algebraMap ℂ B) *
        (Matrix.reindex f f ((X) j)) * planeIsotropicChange.map (algebraMap ℂ B) :=
  orthogonalPlaneCoordinateOfMatrix_matrix (planeCoefficients I e d hd he j f)
    (planeCoefficients_comul I e d hd he j f) (planeCoefficients_counit I e d hd he j f)
    (planeCoefficients_orthogonal I e d hd he j f)

variable [Unique (I j)]

/-- The universal compact sign on a one-dimensional split factor. -/
def lemma47SplitLineSign : GroupLike ℂ B where
  val := (X) j default default
  isGroupLikeElem_val := by
    constructor
    · simpa only [if_pos rfl, ite_true] using splitPositive_counit_entry I e d hd he j default default
    · simpa only [Finset.univ_unique, Finset.sum_singleton] using
        splitPositive_comul_entry I e d hd he j default default

theorem lemma47SplitLineSign_square :
    (lemma47SplitLineSign I e d hd he j : B) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (I j) (I j) B ↦ M default default)
    (lemma47SplitPositiveCoefficients_orthogonal I e d hd he j)
  simpa only [lemma47SplitLineSign, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply, if_pos rfl, ite_true, pow_two] using h

/-- On a point of the compact stabilizer, the line character is the
scalar on its assigned orthogonal factor. -/
theorem lemma47SplitLineSign_point {T : Type} [CommRing T] [Algebra ℂ T]
    (p : B →ₐ[ℂ] T) :
    p (lemma47SplitLineSign I e d hd he j : B) =
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.2 j).val default default :=
  congrArg (fun M : Matrix (I j) (I j) T ↦ M default default)
    (lemma47SplitPositiveCoefficients_map I e d hd he p j)

/-- The prescribed parity character on a real split line, inflated to
the full rational Levi pair. -/
def lemma47SplitLineParity (a : ℕ) : PairCharacter (lemma47SplitLeviPair w) := by
  let c := lemma47SplitLineSign I e d hd he j
  refine squareOnePairCharacter _ (c ^ a) ?_
  change (((c : B) ^ a) ^ 2) = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, lemma47SplitLineSign_square I e d hd he j, one_pow]

end ClassicalFPP.SectionFour
