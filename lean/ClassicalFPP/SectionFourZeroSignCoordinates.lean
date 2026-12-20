import ClassicalFPP.SectionFourCompactCoordinateEvaluation
import ClassicalFPP.SectionFourCompactHopfEquivalence
import ClassicalFPP.SectionFourRationalProductTangent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-! The actual finite diagonal sign Cartan of the original compact group. -/

noncomputable section
open scoped Classical TensorProduct
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

/-- The character group of the rank-r diagonal sign group. -/
abbrev ZeroSignCharacters (r : ℕ) := Multiplicative (Fin r → ZMod 2)

/-- The coordinate Hopf algebra of the finite diagonal sign group. -/
abbrev ZeroSignCoordinateAlgebra (r : ℕ) := MonoidAlgebra ℂ (ZeroSignCharacters r)

instance (r : ℕ) : FiniteDimensional ℂ (ZeroSignCoordinateAlgebra r) := by
  infer_instance

theorem zeroSignCharacter_mul_self {r : ℕ} (g : ZeroSignCharacters r) : g * g = 1 := by
  change Multiplicative.ofAdd (g.toAdd + g.toAdd) = Multiplicative.ofAdd 0
  congr 1
  funext i
  exact CharTwo.add_self_eq_zero _

/-- The i-th sign coordinate is a group-like element of order two. -/
def zeroSignCoordinate (r : ℕ) (i : Fin r) : ZeroSignCoordinateAlgebra r :=
  MonoidAlgebra.of ℂ (ZeroSignCharacters r) (Multiplicative.ofAdd (Pi.single i 1))

theorem zeroSignCoordinate_groupLike (r : ℕ) (i : Fin r) :
    IsGroupLikeElem ℂ (zeroSignCoordinate r i) := MonoidAlgebra.isGroupLikeElem_of _

theorem zeroSignCoordinate_mul_self (r : ℕ) (i : Fin r) :
    zeroSignCoordinate r i * zeroSignCoordinate r i = 1 := by
  rw [zeroSignCoordinate, ← map_mul, zeroSignCharacter_mul_self, map_one]

/-- The finite sign Cartan has zero algebraic tangent Lie algebra. -/
theorem zeroSign_tangent_eq_zero {r : ℕ}
    (D : AlgebraicGroupLieAlgebra ℂ (ZeroSignCoordinateAlgebra r)) : D = 0 := by
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro x
  change tangentFunctional (ZeroSignCoordinateAlgebra r) D x = 0
  have hone : tangentFunctional (ZeroSignCoordinateAlgebra r) D 1 = 0 := by
    have h := tangentFunctional_mul D (1 : ZeroSignCoordinateAlgebra r) 1
    have he : Coalgebra.counit (R := ℂ) (1 : ZeroSignCoordinateAlgebra r) = 1 :=
      map_one (Bialgebra.counitAlgHom ℂ (ZeroSignCoordinateAlgebra r))
    rw [mul_one, he, mul_one, one_mul] at h
    linear_combination -h
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have hg : MonoidAlgebra.of ℂ (ZeroSignCharacters r) g *
        MonoidAlgebra.of ℂ (ZeroSignCharacters r) g = 1 := by
      rw [← map_mul, zeroSignCharacter_mul_self, map_one]
    have h := tangentFunctional_mul D
      (MonoidAlgebra.of ℂ (ZeroSignCharacters r) g) (MonoidAlgebra.of ℂ (ZeroSignCharacters r) g)
    rw [hg, hone, (MonoidAlgebra.isGroupLikeElem_of (R := ℂ) (A := ℂ) g).counit_eq_one,
      one_mul, mul_one] at h
    have htwo : tangentFunctional (ZeroSignCoordinateAlgebra r) D
        (MonoidAlgebra.of ℂ (ZeroSignCharacters r) g) * 2 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp htwo).resolve_right (by norm_num)
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | smul z x hx => simp only [map_smul, hx, smul_zero]

/-- The literal diagonal sign matrix on the two original symplectic blocks. -/
def zeroSignMatrix (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZeroSignCoordinateAlgebra r) :=
  Matrix.fromBlocks (Matrix.diagonal (zeroSignCoordinate r)) 0 0
    (Matrix.diagonal (zeroSignCoordinate r))

private theorem zeroSign_diagonal_square (r : ℕ) :
    Matrix.diagonal (zeroSignCoordinate r) * Matrix.diagonal (zeroSignCoordinate r) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simpa only [zeroSignCoordinate_mul_self] using Matrix.diagonal_one

theorem zeroSignMatrix_symplectic (r : ℕ) :
    zeroSignMatrix r ∈ Matrix.symplecticGroup (Fin r) (ZeroSignCoordinateAlgebra r) := by
  rw [SymplecticGroup.mem_iff]
  simp only [zeroSignMatrix, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    zeroSign_diagonal_square, neg_zero]

theorem zeroSignMatrix_orthogonal (r : ℕ) : (zeroSignMatrix r).transpose * zeroSignMatrix r = 1 := by
  simp only [zeroSignMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, zeroSign_diagonal_square, Matrix.fromBlocks_one]

theorem zeroSignMatrix_diagonal (r : ℕ) :
    zeroSignMatrix r = Matrix.diagonal (Sum.elim (zeroSignCoordinate r) (zeroSignCoordinate r)) := by
  ext (i | i) (j | j) <;> simp [zeroSignMatrix, Matrix.diagonal_apply]

theorem zeroSignMatrix_counit (r : ℕ) :
    (zeroSignMatrix r).map (Bialgebra.counitAlgHom ℂ (ZeroSignCoordinateAlgebra r)) = 1 := by
  rw [zeroSignMatrix_diagonal, Matrix.diagonal_map (map_zero _)]
  convert (Matrix.diagonal_one : Matrix.diagonal (1 : (Fin r ⊕ Fin r) → ℂ) = 1) using 1
  congr 1
  funext i
  cases i <;> exact (zeroSignCoordinate_groupLike r _).counit_eq_one

theorem zeroSignMatrix_comul_matrix (r : ℕ) :
    (zeroSignMatrix r).map (Bialgebra.comulAlgHom ℂ (ZeroSignCoordinateAlgebra r)) =
      (zeroSignMatrix r).map (Algebra.TensorProduct.includeLeft :
        ZeroSignCoordinateAlgebra r →ₐ[ℂ] ZeroSignCoordinateAlgebra r ⊗[ℂ] ZeroSignCoordinateAlgebra r) *
      (zeroSignMatrix r).map (Algebra.TensorProduct.includeRight :
        ZeroSignCoordinateAlgebra r →ₐ[ℂ] ZeroSignCoordinateAlgebra r ⊗[ℂ] ZeroSignCoordinateAlgebra r) := by
  rw [zeroSignMatrix_diagonal, Matrix.diagonal_map (map_zero _),
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i with
  | inl i =>
    change Coalgebra.comul (R := ℂ) (zeroSignCoordinate r i) = _
    rw [(zeroSignCoordinate_groupLike r i).comul_eq_tmul_self]
    simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Sum.elim_inl]
  | inr i =>
    change Coalgebra.comul (R := ℂ) (zeroSignCoordinate r i) = _
    rw [(zeroSignCoordinate_groupLike r i).comul_eq_tmul_self]
    simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Sum.elim_inr]

/-- Restriction from the original compact coordinate algebra to its
literal diagonal sign matrices, with both defining forms retained. -/
def zeroSignRestrictionAlgHom (r : ℕ) :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) →ₐ[ℂ] ZeroSignCoordinateAlgebra r :=
  AlgHom.liftEquiv ℝ ℂ (compactSymplecticCoordinateAlgebra r) (ZeroSignCoordinateAlgebra r)
    (compactCoordinateEval r (zeroSignMatrix r)
      (zeroSignMatrix_symplectic r) (zeroSignMatrix_orthogonal r))

theorem zeroSignRestrictionAlgHom_matrix (r : ℕ) :
    (compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r) = zeroSignMatrix r := by
  apply Matrix.ext
  intro i j
  change zeroSignRestrictionAlgHom r
    ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j) = _
  rw [zeroSignRestrictionAlgHom, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun M ↦ M i j) (compactCoordinateEval_matrix r (zeroSignMatrix r)
    (zeroSignMatrix_symplectic r) (zeroSignMatrix_orthogonal r))

theorem zeroSignRestriction_counit (r : ℕ) :
    (Bialgebra.counitAlgHom ℂ (ZeroSignCoordinateAlgebra r)).comp (zeroSignRestrictionAlgHom r) =
      Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) := by
  apply compactComplexCoordinate_ext r
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M ↦ M i j) (zeroSignMatrix_counit r)
  rw [← zeroSignRestrictionAlgHom_matrix r, Matrix.map_map] at h
  exact h.trans (compactComplexDefiningMatrix_counit r i j).symm

theorem zeroSignRestriction_comul (r : ℕ) :
    (Algebra.TensorProduct.map (zeroSignRestrictionAlgHom r) (zeroSignRestrictionAlgHom r)).comp
        (Bialgebra.comulAlgHom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)) =
      (Bialgebra.comulAlgHom ℂ (ZeroSignCoordinateAlgebra r)).comp (zeroSignRestrictionAlgHom r) := by
  apply compactComplexCoordinate_ext r
  apply Matrix.ext
  intro i j
  have he (i j : Fin r ⊕ Fin r) : zeroSignRestrictionAlgHom r (compactComplexDefiningMatrix r i j) =
      zeroSignMatrix r i j := congrArg (fun M ↦ M i j) (zeroSignRestrictionAlgHom_matrix r)
  change TensorProduct.map (zeroSignRestrictionAlgHom r).toLinearMap
      (zeroSignRestrictionAlgHom r).toLinearMap
      (Coalgebra.comul (R := ℂ) (compactComplexDefiningMatrix r i j)) =
    Coalgebra.comul (R := ℂ) (zeroSignRestrictionAlgHom r (compactComplexDefiningMatrix r i j))
  rw [compactComplexDefiningMatrix_comul, map_sum, he]
  calc
    _ = ∑ l, zeroSignMatrix r i l ⊗ₜ[ℂ] zeroSignMatrix r l j := by
      apply Finset.sum_congr rfl
      intro l _
      change zeroSignRestrictionAlgHom r (compactComplexDefiningMatrix r i l) ⊗ₜ[ℂ]
        zeroSignRestrictionAlgHom r (compactComplexDefiningMatrix r l j) = _
      rw [he, he]
    _ = _ := ?_
  have h := congrArg (fun M ↦ M i j) (zeroSignMatrix_comul_matrix r)
  simpa only [Matrix.map_apply, Matrix.mul_apply, Bialgebra.comulAlgHom_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h.symm

/-- The actual restriction to the finite sign Cartan preserves its Hopf structure. -/
def zeroSignRestriction (r : ℕ) :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) →ₐc[ℂ] ZeroSignCoordinateAlgebra r :=
  BialgHom.ofAlgHom (zeroSignRestrictionAlgHom r)
    (zeroSignRestriction_counit r) (zeroSignRestriction_comul r)

end ClassicalFPP.SectionFour
