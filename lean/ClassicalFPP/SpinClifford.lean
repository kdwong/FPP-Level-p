import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeCoordinateCliffordRealizations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordHalfSpinAction
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SpinClifford

variable {I : Type} {X : Type*} [Fintype I] [AddCommGroup X] [Module ℂ X]

/-- The negative complex bilinear quadratic form on the coordinate vector space. -/
abbrev form (I : Type*) [Fintype I] : QuadraticForm ℂ (I → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : I ↦ ((-1 : ℝ) : ℂ))

theorem form_ortho (i j : I) (hij : i ≠ j) :
    (form I).IsOrtho (Pi.basisFun ℂ I i) (Pi.basisFun ℂ I j) := by
  simpa only [form, Complex.ofReal_neg, Complex.ofReal_one] using
    negativeComplexCoordinate_ortho i j hij

theorem form_coordinate (i : I) : form I (Pi.basisFun ℂ I i) = -1 := by
  simpa only [form, Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_sq i

variable (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- Clifford multiplication in a complex module for the negative coordinate form. -/
def multiplication : (I → ℂ) →ₗ[ℂ] Module.End ℂ X := F.toLinearMap.comp (CliffordAlgebra.ι (form I))

abbrev coordinate (i : I) : Module.End ℂ X := multiplication F (Pi.basisFun ℂ I i)

/-- The bilinear polarization has the manuscript's negative Euclidean normalization. -/
theorem form_polar (v w : I → ℂ) : QuadraticMap.polar (form I) v w = -2 * ∑ i, v i * w i := by
  simp only [QuadraticMap.polar, form, QuadraticMap.weightedSumSquares_apply,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Pi.add_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem multiplication_anticommutator (v w : I → ℂ) :
    multiplication F v * multiplication F w + multiplication F w * multiplication F v =
      (-2 * ∑ i, v i * w i) • (1 : Module.End ℂ X) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := form I) v w
  rw [form_polar] at h
  have ht := congrArg F h
  rw [map_add, map_mul, map_mul, AlgHom.commutes] at ht
  simpa only [multiplication, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.algebraMap_eq_smul_one] using ht

theorem coordinate_square (i : I) : coordinate F i * coordinate F i = -1 := by
  have h := CliffordAlgebra.comp_ι_sq_scalar F (Pi.basisFun ℂ I i)
  rw [form_coordinate] at h
  simpa only [coordinate, multiplication, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_neg, map_one] using h

theorem coordinate_square_apply (i : I) (x : X) : coordinate F i (coordinate F i x) = -x := by
  have h := congrArg (fun T : Module.End ℂ X ↦ T x) (coordinate_square F i)
  simpa only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] using h

theorem coordinate_anticommute {i j : I} (hij : i ≠ j) :
    coordinate F i * coordinate F j = -(coordinate F j * coordinate F i) := by
  have h := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (form_ortho i j hij)
  simpa only [coordinate, multiplication, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul, map_neg] using congrArg F h

/-- Contraction by Clifford multiplication. -/
def contraction : (I → ℂ) ⊗[ℂ] X →ₗ[ℂ] X := TensorProduct.lift (multiplication F)

/-- The orthonormal tensor inclusion, with the order of factors fixed. -/
def inclusion : X →ₗ[ℂ] (I → ℂ) ⊗[ℂ] X :=
  ∑ i, ((TensorProduct.mk ℂ (I → ℂ) X) (Pi.basisFun ℂ I i)).comp (coordinate F i)

theorem contraction_inclusion (x : X) :
    contraction F (inclusion F x) = -(Fintype.card I : ℂ) • x := by
  simp only [inclusion, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, contraction,
    TensorProduct.mk_apply, TensorProduct.lift.tmul, coordinate_square_apply,
    Finset.sum_const, Finset.card_univ]
  simp only [neg_smul, Nat.cast_smul_eq_nsmul, smul_neg]

theorem inclusion_injective [Nonempty I] : Function.Injective (inclusion F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := contraction_inclusion F x
  rw [hx, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (neg_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero))

variable [LinearOrder I]

/-- The normalized volume operator determines the two chiralities. -/
def volume : Module.End ℂ X := F (normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I))

theorem volume_square : volume F * volume F = 1 := by
  rw [volume, ← map_mul, normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I)
    form_ortho form_coordinate, map_one]

abbrev chirality (ε : ℂ) : Submodule ℂ X := (volume F).eigenspace ε

/-- In even dimension every vector reverses chirality. -/
theorem volume_multiplication (he : Even (Fintype.card I)) (v : I → ℂ) :
    volume F * multiplication F v = -(multiplication F v * volume F) := by
  let Ω := normalizedCoordinateCliffordVolume (form I) (Pi.basisFun ℂ I)
  have hΩ : Ω * Ω = 1 := normalizedCoordinateCliffordVolume_sq (form I) (Pi.basisFun ℂ I)
    form_ortho form_coordinate
  have h := normalizedVolume_conjugation_eq_involute (form I) (Pi.basisFun ℂ I)
    form_ortho he hΩ (CliffordAlgebra.ι (form I) v)
  rw [CliffordAlgebra.involute_ι] at h
  change Ω * CliffordAlgebra.ι (form I) v * Ω = -CliffordAlgebra.ι (form I) v at h
  have ht := congrArg (fun z ↦ z * Ω) h
  simp only [mul_assoc, hΩ, mul_one, neg_mul] at ht
  simpa only [Ω, volume, multiplication, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul, map_neg] using congrArg F ht

theorem multiplication_mem_chirality (he : Even (Fintype.card I)) (ε : ℂ)
    (v : I → ℂ) {x : X} (hx : x ∈ chirality F ε) :
    multiplication F v x ∈ chirality F (-ε) := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have h := congrArg (fun T : Module.End ℂ X ↦ T x) (volume_multiplication F he v)
  change volume F (multiplication F v x) = -multiplication F v (volume F x) at h
  rw [h, hx, map_smul, neg_smul]

/-- The actual coordinate Clifford map between the two chirality spaces. -/
def halfMultiplication (he : Even (Fintype.card I)) (ε : ℂ) (i : I) :
    chirality F ε →ₗ[ℂ] chirality F (-ε) :=
  ((coordinate F i).comp (chirality F ε).subtype).codRestrict _
    (fun x ↦ multiplication_mem_chirality F he ε (Pi.basisFun ℂ I i) x.property)

@[simp] theorem halfMultiplication_val (he : Even (Fintype.card I)) (ε : ℂ) (i : I)
    (x : chirality F ε) : (halfMultiplication F he ε i x).val = coordinate F i x.val := rfl

theorem halfMultiplication_bijective (he : Even (Fintype.card I)) (ε : ℂ) (i : I) :
    Function.Bijective (halfMultiplication F he ε i) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply neg_injective
    have h' := congrArg (coordinate F i) (congrArg Subtype.val h)
    simpa only [halfMultiplication_val, coordinate_square_apply] using h'
  · intro y
    have hy : -(coordinate F i y.val) ∈ chirality F ε :=
      (chirality F ε).neg_mem (by
        simpa only [neg_neg] using
          multiplication_mem_chirality F he (-ε) (Pi.basisFun ℂ I i) y.property)
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    change coordinate F i (-(coordinate F i y.val)) = y.val
    rw [map_neg, coordinate_square_apply, neg_neg]

def halfMultiplicationEquiv (he : Even (Fintype.card I)) (ε : ℂ) (i : I) :
    chirality F ε ≃ₗ[ℂ] chirality F (-ε) :=
  LinearEquiv.ofBijective _ (halfMultiplication_bijective F he ε i)

/-- The spin infinitesimal rotation in an oriented coordinate plane. -/
def rotation (i j : I) : Module.End ℂ X := (- (1 / 2 : ℂ)) • (coordinate F i * coordinate F j)

omit [LinearOrder I] in
theorem rotation_coordinate (i j : I) : rotation F i j * coordinate F j = (1 / 2 : ℂ) • coordinate F i := by
  rw [rotation, Algebra.smul_mul_assoc, mul_assoc, coordinate_square, mul_neg, mul_one,
    smul_neg, neg_smul, neg_neg]

omit [LinearOrder I] in
theorem rotation_commutator_right {i j : I} (hij : i ≠ j) :
    rotation F i j * coordinate F j - coordinate F j * rotation F i j = coordinate F i := by
  have ht : coordinate F j * (coordinate F i * coordinate F j) = coordinate F i := by
    rw [← mul_assoc, coordinate_anticommute F hij.symm, neg_mul, mul_assoc,
      coordinate_square, mul_neg, mul_one, neg_neg]
  rw [rotation_coordinate, rotation, Algebra.mul_smul_comm, ht, ← sub_smul]
  norm_num

omit [LinearOrder I] in
theorem rotation_commutator_left {i j : I} (hij : i ≠ j) :
    rotation F i j * coordinate F i - coordinate F i * rotation F i j = -coordinate F j := by
  have ht : (coordinate F i * coordinate F j) * coordinate F i = coordinate F j := by
    rw [mul_assoc, coordinate_anticommute F hij.symm, mul_neg, ← mul_assoc,
      coordinate_square, neg_mul, one_mul, neg_neg]
  rw [rotation, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ht, ← mul_assoc,
    coordinate_square, neg_mul, one_mul, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

end ClassicalFPP.SpinClifford
