import ClassicalFPP.SplitSymplecticEndEvaluation
import Mathlib.Algebra.Lie.Matrix
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section

open MvPolynomial
open scoped BigOperators TensorProduct Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "P" => MvPolynomial I ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The defining representation in the degree-one part of the symmetric algebra. -/
def linearPolynomial : (I → ℂ) →ₗ[ℂ] P :=
  (Pi.basisFun ℂ I).constr ℂ X

theorem linearPolynomial_basis (i : I) :
    linearPolynomial (Pi.single i 1) = (X i : P) := by
  simpa only [linearPolynomial, Pi.basisFun_apply] using
    (Pi.basisFun ℂ I).constr_basis ℂ (X : I → P) i

omit [DecidableEq I] in
theorem linearPolynomial_symmetricAlgebra (v : I → ℂ) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ I)
      (SymmetricAlgebra.ι ℂ (I → ℂ) v) = linearPolynomial v := by
  have he : (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ I)).toLinearMap.comp
      (SymmetricAlgebra.ι ℂ (I → ℂ)) = linearPolynomial := by
    apply (Pi.basisFun ℂ I).ext
    intro i
    change SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ I)
      (SymmetricAlgebra.ι ℂ (I → ℂ) ((Pi.basisFun ℂ I) i)) = _
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
    exact ((Pi.basisFun ℂ I).constr_basis ℂ (X : I → P) i).symm
  exact LinearMap.congr_fun he v

omit [DecidableEq I] in
theorem linearPolynomial_homogeneous (v : I → ℂ) :
    (linearPolynomial v).IsHomogeneous 1 := by
  rw [linearPolynomial, Module.Basis.constr_apply_fintype]
  exact IsHomogeneous.sum _ _ _ fun i _ => by
    simpa only [smul_eq_C_mul] using
      (isHomogeneous_X ℂ i).C_mul (((Pi.basisFun ℂ I).equivFun v) i)

/-- The derivation extending the defining matrix action on linear generators. -/
def definingDerivation (M : Matrix I I ℂ) : Derivation ℂ P P :=
  mkDerivation ℂ fun i => linearPolynomial (M *ᵥ Pi.single i 1)

theorem definingDerivation_X (M : Matrix I I ℂ) (i : I) :
    definingDerivation M (X i) = linearPolynomial (M *ᵥ Pi.single i 1) :=
  mkDerivation_X _ _ _

theorem definingDerivation_linear (M : Matrix I I ℂ) (v : I → ℂ) :
    definingDerivation M (linearPolynomial v) = linearPolynomial (M *ᵥ v) := by
  have he : (definingDerivation M).toLinearMap.comp linearPolynomial =
      linearPolynomial.comp (Matrix.toLin' M) := by
    apply (Pi.basisFun ℂ I).ext
    intro i
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, linearPolynomial_basis,
      Derivation.coeFn_coe, definingDerivation_X, Matrix.toLin'_apply]
  exact LinearMap.congr_fun he v

/-- The induced Lie algebra action on the symmetric algebra. -/
def definingPolynomialAction : Matrix I I ℂ →ₗ⁅ℂ⁆ Derivation ℂ P P where
  toFun := definingDerivation
  map_add' M N := by
    apply derivation_ext
    intro i
    simp only [definingDerivation, mkDerivation_X, Derivation.add_apply, Matrix.add_mulVec, map_add]
  map_smul' c M := by
    apply derivation_ext
    intro i
    simp only [definingDerivation, mkDerivation_X, Derivation.smul_apply, Matrix.smul_mulVec,
      map_smul, RingHom.id_apply]
  map_lie' := by
    intro M N
    apply derivation_ext
    intro i
    simp only [definingDerivation_X, Derivation.commutator_apply, definingDerivation_linear,
      Ring.lie_def, Matrix.sub_mulVec, map_sub, Matrix.mulVec_mulVec]

theorem definingDerivation_matrixUnit (a b : I) :
    definingDerivation (Matrix.single a b (1 : ℂ)) = (X a : P) • pderiv b := by
  apply derivation_ext
  intro i
  simp only [definingDerivation_X, Matrix.single_mulVec_eq, one_mul, map_smul,
    linearPolynomial_basis, Derivation.smul_apply, pderiv_X]
  simp [Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]

theorem definingDerivation_eq_sum (M : Matrix I I ℂ) :
    definingDerivation M = ∑ i, linearPolynomial (M *ᵥ Pi.single i 1) • pderiv i := by
  apply derivation_ext
  intro j
  rw [definingDerivation_X]
  change _ = Derivation.coeFnAddMonoidHom
    (∑ i, linearPolynomial (M *ᵥ Pi.single i 1) • pderiv i) (X j)
  rw [map_sum]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply,
    smul_eq_mul, pderiv_X, Pi.single_apply, mul_ite]

/-- The defining action preserves the symmetric square. -/
theorem definingDerivation_quadratic (M : Matrix I I ℂ) (p : P) (hp : p.IsHomogeneous 2) :
    (definingDerivation M p).IsHomogeneous 2 := by
  rw [definingDerivation_eq_sum]
  change (Derivation.coeFnAddMonoidHom
    (∑ i, linearPolynomial (M *ᵥ Pi.single i 1) • pderiv i) p).IsHomogeneous 2
  rw [map_sum]
  simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
    Derivation.smul_apply, smul_eq_mul]
  exact IsHomogeneous.sum _ _ _ fun _ _ => (linearPolynomial_homogeneous _).mul hp.pderiv

/-- Coordinates on the usual dual of the defining representation. -/
def coordinateCovector (w : I → ℂ) : Module.Dual ℂ (I → ℂ) :=
  ∑ i, w i • LinearMap.proj i

omit [DecidableEq I] in
theorem coordinateCovector_apply (w v : I → ℂ) :
    coordinateCovector w v = dotProduct w v := by
  simp [coordinateCovector, dotProduct]

def coordinateCovectorEquiv : (I → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (I → ℂ) :=
  (Pi.basisFun ℂ I).toDualEquiv

theorem coordinateCovectorEquiv_apply (w : I → ℂ) :
    coordinateCovectorEquiv w = coordinateCovector w := by
  apply (Pi.basisFun ℂ I).ext
  intro i
  change (Pi.basisFun ℂ I).toDual w ((Pi.basisFun ℂ I) i) = _
  rw [Module.Basis.toDual_eq_repr]
  simp [Pi.basisFun_apply, coordinateCovector_apply, dotProduct, Pi.single_apply, mul_ite]

/-- The action used in the end calculation is the standard dual action,
with the scalar trace action of the determinant character. -/
theorem determinantDualAction_covector (A : ℂ) (M : Matrix I I ℂ) (w : I → ℂ) :
    coordinateCovector (determinantDualAction A M w) =
      (A * M.trace) • coordinateCovector w + ⁅M, coordinateCovector w⁆ := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.Dual.lie_apply,
    Matrix.lie_apply, coordinateCovector_apply, smul_eq_mul]
  rw [determinantDualAction, sub_dotProduct, smul_dotProduct]
  have ht : dotProduct (M.transpose *ᵥ w) v = dotProduct w (M *ᵥ v) :=
    (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec M v w)
  rw [ht]
  ring

def determinantDualEnd (A : ℂ) (M : Matrix I I ℂ) : Module.End ℂ (I → ℂ) :=
  (A * M.trace) • LinearMap.id - Matrix.toLin' M.transpose

theorem determinantDualEnd_apply (A : ℂ) (M : Matrix I I ℂ) (w : I → ℂ) :
    determinantDualEnd A M w = determinantDualAction A M w := by
  simp [determinantDualEnd, determinantDualAction, Matrix.toLin'_apply]

theorem determinantDualEnd_matrixUnit (A : ℂ) (a b : I) (w : I → ℂ) (i : I) :
    determinantDualEnd A (Matrix.single a b 1) w i =
      (if b = a then A * w i else 0) - (if i = b then w a else 0) := by
  rw [determinantDualEnd_apply]
  simp only [determinantDualAction, Pi.sub_apply, Pi.smul_apply, Matrix.transpose_single,
    Matrix.single_mulVec_eq, smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp [Matrix.trace_single_eq_same, Pi.single_apply, mul_ite]
  · simp [Matrix.trace_single_eq_of_ne a b (1 : ℂ) h, Ne.symm h, Pi.single_apply, mul_ite]

/-- The genuine tensor Casimir on the symmetric algebra tensored with
the determinant twist of the dual defining representation. -/
def tensorCasimirEnd (A : ℂ) : Module.End ℂ (P ⊗[ℂ] (I → ℂ)) :=
  ∑ a, ∑ b, TensorProduct.map
    (definingDerivation (Matrix.single a b 1)).toLinearMap
    (determinantDualEnd A (Matrix.single b a 1))

/-- The polynomial expression in Lemma 4.8 is the tensor Casimir in the
canonical tensor coordinates supplied by Mathlib. -/
theorem tensorCasimir_coordinates (A : ℂ) (t : P ⊗[ℂ] (I → ℂ)) :
    TensorProduct.piScalarRight ℂ ℂ P I (tensorCasimirEnd A t) =
      tensorCasimir A (TensorProduct.piScalarRight ℂ ℂ P I t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
      funext i
      simp [tensorCasimir_eq]
  | tmul p w =>
      funext i
      simp only [tensorCasimirEnd, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        Finset.sum_apply, smul_eq_C_mul, tensorCasimir,
        pderiv_C_mul, Derivation.coeFn_coe]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [determinantDualEnd_matrixUnit, definingDerivation_matrixUnit]
      simp only [Derivation.smul_apply, smul_eq_mul, map_sub, apply_ite, map_zero, map_mul]
      split_ifs <;> ring
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      funext i
      simp [tensorCasimir_eq, mul_add, Finset.sum_add_distrib, add_sub_add_comm]

end ClassicalFPP.SplitSymplecticEnd
