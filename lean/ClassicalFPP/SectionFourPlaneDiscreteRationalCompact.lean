import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights
import ClassicalFPP.SectionFourDefiningComodule
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.BilinearStabilizerScheme

/-! The full rational orthogonal-plane coaction on the existing two
discrete-series weight strings, in isotropic coordinates. -/

noncomputable section

open CategoryTheory Matrix Langlands.ClassicalAndExceptionalGroups
open TauCeti.GeneralLinear
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The orthogonal form in the positive and negative isotropic basis. -/
def planeOrthogonalIsotropicForm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The coordinate Hopf algebra of the entire complex orthogonal plane,
including its two components. -/
abbrev planeOrthogonalCoordinateAlgebra : CommHopfAlgCat ℂ :=
  bilinearStabilizerCoordinateHopfAlgebra planeOrthogonalIsotropicForm

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "H" => coordinateHopfAlgebra ℂ 2

private def planeOrthogonalQuotient : H ⟶ O :=
  CommHopfAlgCat.mkQuotient H (bilinearStabilizerHopfIdeal planeOrthogonalIsotropicForm)

def planeOrthogonalGenericMatrix : Matrix (Fin 2) (Fin 2) O :=
  bilinearStabilizerGenericMatrix planeOrthogonalIsotropicForm

local notation "M" => planeOrthogonalGenericMatrix

theorem planeOrthogonalGenericMatrix_comul (i j : Fin 2) :
    Coalgebra.comul (R := ℂ) ((M) i j) =
      ∑ l, (M) i l ⊗ₜ[ℂ] (M) l j := by
  let q := planeOrthogonalQuotient.hom
  have hg : Coalgebra.comul (R := ℂ) (genericMatrix ℂ 2 i j) =
      ∑ l, genericMatrix ℂ 2 i l ⊗ₜ[ℂ] genericMatrix ℂ 2 l j := by
    have h := congrArg (fun A ↦ A i j) (map_comul_genericMatrix ℂ 2)
    simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  change Coalgebra.comul (R := ℂ) (q (genericMatrix ℂ 2 i j)) =
    ∑ l, q (genericMatrix ℂ 2 i l) ⊗ₜ[ℂ] q (genericMatrix ℂ 2 l j)
  rw [← CoalgHomClass.map_comp_comul_apply q, hg]
  simp only [map_sum, TensorProduct.map_tmul]
  rfl

theorem planeOrthogonalGenericMatrix_counit (i j : Fin 2) :
    Coalgebra.counit (R := ℂ) ((M) i j) = if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℂ)
    (planeOrthogonalQuotient.hom (genericMatrix ℂ 2 i j)) = _
  rw [CoalgHomClass.counit_comp_apply]
  have h := congrArg (fun A ↦ A i j) (map_counit_genericMatrix ℂ 2)
  simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] using h

/-- The two entries of each isotropic row have zero product. This is an
identity in the full coordinate algebra, including both components. -/
theorem planeOrthogonalGenericMatrix_row_product (i : Fin 2) :
    (M) i 0 * (M) i 1 = 0 := by
  have hJ : planeOrthogonalIsotropicForm.map (algebraMap ℂ O) =
      !![(0 : O), 1; 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact map_zero (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_one (algebraMap ℂ O)
    · exact map_zero (algebraMap ℂ O)
  have hform := bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm
  change (M) * planeOrthogonalIsotropicForm.map (algebraMap ℂ O) * (M).transpose =
    planeOrthogonalIsotropicForm.map (algebraMap ℂ O) at hform
  rw [hJ] at hform
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) O ↦ A i i)
    hform
  have hr : (M) i 0 * (M) i 1 + (M) i 1 * (M) i 0 = 0 := by
    fin_cases i <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h
  rw [mul_comm ((M) i 1) ((M) i 0)] at hr
  have hs : (2 : ℂ) • ((M) i 0 * (M) i 1) = 0 := by
    simpa only [two_smul] using hr
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

private theorem positive_add_pow_of_mul_zero
    {R : Type*} [CommSemiring R] (x y : R) (hxy : x * y = 0)
    (d : ℕ) (hd : 0 < d) : (x + y) ^ d = x ^ d + y ^ d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  clear hd
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : x ^ (n + 1) * y = 0 := by
      rw [pow_succ, mul_assoc, hxy, mul_zero]
    have h₂ : y ^ (n + 1) * x = 0 := by
      rw [pow_succ, mul_assoc, mul_comm y x, hxy, mul_zero]
    calc
      (x + y) ^ (n + 1 + 1) = (x ^ (n + 1) + y ^ (n + 1)) * (x + y) := by
        rw [pow_succ, ih]
      _ = x ^ (n + 1) * x + y ^ (n + 1) * y := by
        rw [add_mul, mul_add, mul_add, h₁, h₂, add_zero, zero_add]
      _ = x ^ (n + 1 + 1) + y ^ (n + 1 + 1) := by simp only [pow_succ]

theorem planeOrthogonalGenericMatrix_pow_comul (d : ℕ) (hd : 0 < d) (i j : Fin 2) :
    Coalgebra.comul (R := ℂ) ((M) i j ^ d) =
      ∑ l, ((M) i l ^ d) ⊗ₜ[ℂ] ((M) l j ^ d) := by
  have hz : ((M) i 0 ⊗ₜ[ℂ] (M) 0 j) * ((M) i 1 ⊗ₜ[ℂ] (M) 1 j) = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, planeOrthogonalGenericMatrix_row_product,
      TensorProduct.zero_tmul]
  change (Bialgebra.comulAlgHom ℂ O) ((M) i j ^ d) = _
  rw [map_pow]
  change (Coalgebra.comul (R := ℂ) ((M) i j)) ^ d = _
  rw [planeOrthogonalGenericMatrix_comul, Fin.sum_univ_two,
    positive_add_pow_of_mul_zero _ _ hz d hd, Fin.sum_univ_two]
  simp only [Algebra.TensorProduct.tmul_pow]

theorem planeOrthogonalGenericMatrix_pow_counit (d : ℕ) (hd : 0 < d) (i j : Fin 2) :
    Coalgebra.counit (R := ℂ) ((M) i j ^ d) = if i = j then 1 else 0 := by
  change (Bialgebra.counitAlgHom ℂ O) ((M) i j ^ d) = _
  rw [map_pow]
  change (Coalgebra.counit (R := ℂ) ((M) i j)) ^ d = _
  rw [planeOrthogonalGenericMatrix_counit]
  by_cases hij : i = j <;> simp [hij, Nat.ne_of_gt hd]

/-- The two extreme coefficients of a positive integral circle weight. -/
def planeOrthogonalPowerCoefficient (d : ℕ) : Matrix Bool Bool O :=
  fun t s ↦ (M) (if t then 0 else 1) (if s then 0 else 1) ^ d

private theorem planeOrthogonalPowerCoefficient_comul
    (d : ℕ) (hd : 0 < d) (i j : Bool) :
    Coalgebra.comul (R := ℂ) (planeOrthogonalPowerCoefficient d i j) =
      ∑ l, planeOrthogonalPowerCoefficient d i l ⊗ₜ[ℂ]
        planeOrthogonalPowerCoefficient d l j := by
  simpa [planeOrthogonalPowerCoefficient, Fin.sum_univ_two, Fintype.sum_bool, add_comm] using
    planeOrthogonalGenericMatrix_pow_comul d hd
      (if i then 0 else 1) (if j then 0 else 1)

private theorem planeOrthogonalPowerCoefficient_counit
    (d : ℕ) (hd : 0 < d) (i j : Bool) :
    Coalgebra.counit (R := ℂ) (planeOrthogonalPowerCoefficient d i j) =
      if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℂ)
    ((M) (if i then 0 else 1) (if j then 0 else 1) ^ d) = _
  rw [planeOrthogonalGenericMatrix_pow_counit d hd]
  cases i <;> cases j <;> norm_num

/-- The two-dimensional rational compact module with torus weights
$(d,-d)$ and the reflection exchanging its coordinate vectors. -/
def planeOrthogonalWeightPair (d : ℕ) (hd : 0 < d) :
    TauCeti.Comodule ℂ O (Bool → ℂ) :=
  definingMatrixComodule (planeOrthogonalPowerCoefficient d)
    (planeOrthogonalPowerCoefficient_comul d hd) (planeOrthogonalPowerCoefficient_counit d hd)

theorem planeOrthogonalWeightPair_coact_basis (d : ℕ) (hd : 0 < d) (s : Bool) :
    (planeOrthogonalWeightPair d hd).coact (Pi.basisFun ℂ Bool s) =
      ∑ t : Bool, (Pi.basisFun ℂ Bool t) ⊗ₜ[ℂ] planeOrthogonalPowerCoefficient d t s :=
  definingMatrixCoact_basis _ s

def planeDiscreteRationalCompactCoact (k : ℕ) :
    planeDiscreteCarrier →ₗ[ℂ] planeDiscreteCarrier ⊗[ℂ] O :=
  Finsupp.linearCombination ℂ (fun p : Bool × ℕ ↦
    ∑ t : Bool, planeDiscreteBasis t p.2 ⊗ₜ[ℂ]
      planeOrthogonalPowerCoefficient (k + 2 * p.2) t p.1)

theorem planeDiscreteRationalCompactCoact_basis (k : ℕ) (s : Bool) (n : ℕ) :
    planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n) =
      ∑ t : Bool, planeDiscreteBasis t n ⊗ₜ[ℂ]
        planeOrthogonalPowerCoefficient (k + 2 * n) t s := by
  simp [planeDiscreteRationalCompactCoact, planeDiscreteBasis]

/-- The actual rational action of the full orthogonal plane on the
existing discrete-series carrier, with its two circle-weight strings. -/
def planeDiscreteRationalCompact (k : ℕ) (hk : 0 < k) :
    TauCeti.Comodule ℂ O planeDiscreteCarrier where
  coact := planeDiscreteRationalCompactCoact k
  coassoc := by
    apply Finsupp.lhom_ext
    rintro ⟨s, n⟩ c
    rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
    congr 1
    change TensorProduct.assoc ℂ planeDiscreteCarrier O O
        ((planeDiscreteRationalCompactCoact k).rTensor O
          (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n))) =
      Coalgebra.comul.lTensor planeDiscreteCarrier
        (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n))
    have hd : 0 < k + 2 * n := by omega
    rw [planeDiscreteRationalCompactCoact_basis k s n]
    simp only [planeDiscreteRationalCompactCoact_basis k, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      planeOrthogonalPowerCoefficient_comul _ hd]
    rw [Finset.sum_comm]
  lTensor_counit_comp_coact := by
    apply Finsupp.lhom_ext
    rintro ⟨s, n⟩ c
    rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
    congr 1
    change Coalgebra.counit.lTensor planeDiscreteCarrier
        (planeDiscreteRationalCompactCoact k (planeDiscreteBasis s n)) =
      planeDiscreteBasis s n ⊗ₜ[ℂ] 1
    have hd : 0 < k + 2 * n := by omega
    rw [planeDiscreteRationalCompactCoact_basis k s n]
    simp only [map_sum,
      LinearMap.lTensor_tmul, planeOrthogonalPowerCoefficient_counit _ hd]
    simp [apply_ite, eq_comm]

end ClassicalFPP.SectionFour.RealPlane
