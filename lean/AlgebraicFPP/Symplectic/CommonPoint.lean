import SharedGK.Modules.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.FiniteStability

/-! Specialization of two dominant morphisms of affine varieties. -/

noncomputable section
open TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000

namespace ClassicalFPP.CommonPoint

variable {k : Type} [Field k] [IsAlgClosed k]

/-- A nonzero affine algebra over an algebraically closed field has a
rational point. -/
theorem point (k D : Type) [Field k] [IsAlgClosed k] [CommRing D] [Nontrivial D]
    [Algebra k D] [Algebra.FiniteType k D] : Nonempty (D →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal D
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (D ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  let ψ : (D ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨ψ.comp (Ideal.Quotient.mkₐ k m)⟩

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra k R] [Algebra k A] [Algebra k B]
  [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- Two dominant morphisms to the same affine variety have a common
value at rational points. -/
theorem common (f : R →ₐ[k] A) (g : R →ₐ[k] B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (x : A →ₐ[k] k) (y : B →ₐ[k] k), ∀ r, x (f r) = y (g r) := by
  let : Algebra R A := f.toRingHom.toAlgebra
  let : Algebra R B := g.toRingHom.toAlgebra
  let : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq (fun c ↦ (f.commutes c).symm)
  let : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq (fun c ↦ (g.commutes c).symm)
  have : Nontrivial (A ⊗[R] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R A B hf hg
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType k R B
  have : Algebra.FiniteType k (A ⊗[R] B) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) inferInstance
  obtain ⟨φ⟩ := point k (A ⊗[R] B)
  let i : A →ₐ[k] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[k] A ⊗[R] B := Algebra.TensorProduct.includeRight.restrictScalars k
  refine ⟨φ.comp i,φ.comp j,fun r ↦ congrArg φ ?_⟩
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A) (B := B) r

/-- Both points may be required to belong to prescribed nonempty
principal open sets. -/
theorem common_away (f : R →ₐ[k] A) (g : R →ₐ[k] B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (x : A →ₐ[k] k) (y : B →ₐ[k] k),
      x a ≠ 0 ∧ y b ≠ 0 ∧ ∀ r, x (f r) = y (g r) := by
  have ha' := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have hb' := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) ha'
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away b) hb'
  let i := IsScalarTower.toAlgHom k A (Localization.Away a)
  let j := IsScalarTower.toAlgHom k B (Localization.Away b)
  obtain ⟨x,y,h⟩ := common (i.comp f) (j.comp g)
    ((IsLocalization.injective (Localization.Away a) ha').comp hf)
    ((IsLocalization.injective (Localization.Away b) hb').comp hg)
  refine ⟨x.comp i,y.comp j,?_,?_,h⟩
  · exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map x).ne_zero
  · exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).map y).ne_zero

end ClassicalFPP.CommonPoint
