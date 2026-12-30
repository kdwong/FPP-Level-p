import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactHighestLine
import AlgebraicFPP.UnitaryExtremalDifference

/-! The diagonal character of the functional obtained by restriction to a highest line. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}

theorem diagonal_lift (C : UnitaryMatrixCoordinates F) (a : (I) → ℂ) :
    ∃ T, C.compactMatrixMap T = diagonal a := by
  apply (C.compactMatrixMap_range _).mpr
  intro i j h
  exact diagonal_apply_ne _ (fun e ↦ h (congrArg (row p q) e))

theorem CompactCoefficients.diagonal_functional (h : C.CompactCoefficients τ σ b)
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y)
    (D : K) (d : (I) → ℂ) (hd : C.compactMatrixMap D = diagonal d)
    (u v : I) (y : Vᶜ σ) :
    φ (b u v (typeLie σ D y)) =
      ((∑ i, μ.matrixEntry i * d i) + (d u - d v)) * φ (b u v y) := by
  choose T hT using fun i : I ↦ C.compact_unit i i rfl
  have he : D = ∑ i, d i • T i := by
    apply C.compactMatrixMap_injective
    rw [hd,map_sum]
    simp only [map_smul,hT]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    rw [diagonal_apply_ne _ hij,Matrix.sum_apply]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have e : ¬ (k = i ∧ k = j) := fun hh ↦ hij (hh.1.symm.trans hh.2)
    simp [Matrix.smul_apply,Matrix.single_apply,e]
  have hu (i : I) (x : Vᶜ τ) : φ (typeLie τ (T i) x) = μ.matrixEntry i * φ x := by
    rw [hl (T i) (Pi.single i 1) (by rw [diagonal_single,hT])]
    simp [Pi.single_apply]
  rw [he]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [fun i ↦ (h (T i) i i (hT i)).dual_diagonal (hu i)]
  simp only [← mul_assoc,← Finset.sum_mul,mul_add,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [mul_comm (d _) (μ.matrixEntry _)]

end UnitaryMatrixCoordinates

end ClassicalFPP
