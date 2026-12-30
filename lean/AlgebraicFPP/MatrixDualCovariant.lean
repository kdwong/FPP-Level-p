import AlgebraicFPP.CyclicCovariantWeight
import ClassicalFPP.SectionFourMatrixTensorOccurrence

/-! The leading coefficient in the integral matrix tensor rule. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "p" => matrixUpperStrictLie (n + 1)
local notation "A" => UniversalEnvelopingAlgebra ℂ p

/-- A vector satisfying the simple root conditions extends to a
highest map on the contragredient module, taking the prescribed
value on the dual of the highest line. -/
theorem matrix_covariant_with_value
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule M V] [LieModule ℂ M V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule M W] [LieModule ℂ M W]
    (μ ν : Fin (n + 1) → ℤ) (φ₀ : Module.Dual ℂ V)
    (hφ : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), φ₀⁆ = -matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • φ₀)
    (hgen : LieSubmodule.lieSpan ℂ p {φ₀} = ⊤)
    (e : letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
      (A ⧸ matrixUpperPowerIdeal n (fun i ↦ (μ i.castSucc - μ i.succ).toNat)) ≃ₗ[A]
        Module.Dual ℂ V)
    (he : e ((matrixUpperPowerIdeal n (fun i ↦ (μ i.castSucc - μ i.succ).toNat)).mkQ 1) = φ₀)
    (w : W) (hw : MatrixWeightRootConditions (toEnd ℂ M W) μ ν w) :
    ∃ f : Module.Dual ℂ V →ₗ[ℂ] W, f φ₀ = w ∧
      (∀ X ∈ p, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆) ∧
      ∀ H : matrixDiagonalLie (n + 1),
        ⁅(H : M), f⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • f := by
  let m : Fin n → ℕ := fun i ↦ (μ i.castSucc - μ i.succ).toNat
  let J := matrixUpperPowerIdeal n m
  letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
  letI : IsScalarTower ℂ A (Module.Dual ℂ V) := isScalarTower_asModule ℂ p (Module.Dual ℂ V)
  letI : Module A W := asModule ℂ p W
  letI : IsScalarTower ℂ A W := isScalarTower_asModule ℂ p W
  let F := LinearMap.toSpanSingleton A W w
  have hact (X : p) (k : ℕ) :
      (UniversalEnvelopingAlgebra.ι ℂ X : A) ^ k • w =
        (toEnd ℂ M W (X : M) ^ k) w := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, asModule_ι_smul, LieSubalgebra.coe_bracket_of_module,
        Module.End.mul_apply, LieModule.toEnd_apply_apply, ih]
  have hJ : J ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n i) : A) ^ (m i + 1) • w = 0
    rw [hact]
    exact hw.2.2 i
  let a : (A ⧸ J) →ₗ[A] W := J.liftQ F hJ
  have ha : a (J.mkQ 1) = w := by
    change (1 : A) • w = w
    exact one_smul A w
  let L : Module.Dual ℂ V →ₗ[A] W := a.comp e.symm.toLinearMap
  let f : Module.Dual ℂ V →ₗ[ℂ] W := L.restrictScalars ℂ
  have hfl : f φ₀ = w := by
    change a (e.symm φ₀) = w
    rw [← he, e.symm_apply_apply]
    exact ha
  have hcov (X : M) (hX : X ∈ p) (φ : Module.Dual ℂ V) :
      ⁅X, f φ⁆ = f ⁅X, φ⁆ := by
    calc
      ⁅X, f φ⁆ = (UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : p) : A) • L φ := by
        rw [asModule_ι_smul, LieSubalgebra.coe_bracket_of_module]
        rfl
      _ = L ((UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : p) : A) • φ) := (L.map_smul _ _).symm
      _ = f ⁅X, φ⁆ := by rw [asModule_ι_smul, LieSubalgebra.coe_bracket_of_module]; rfl
  have hweight (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), f φ₀⁆ =
        matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ)) H • f φ₀ := by
    rw [hfl]
    have h := hw.2.1 H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hrow :
      matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ)) -
        (-matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ))) =
      matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) := by
    ext H
    change (∑ i, ((ν i - μ i : ℤ) : ℂ) * H.val i i) -
      -(∑ i, (μ i : ℂ) * H.val i i) = ∑ i, (ν i : ℂ) * H.val i i
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨f,hfl,hcov,?_⟩
  have h := ClassicalFPP.SectionFive.weight_of_cyclic (g := M)
    (matrixDiagonalLie (n + 1)) p
    (-matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ))) φ₀ hgen
    (fun H X hX ↦ matrixDiagonal_normalizes_upper (n + 1) H ⟨X, hX⟩)
    f hcov (fun H ↦ by simpa only [LinearMap.neg_apply] using hφ H) hweight
  rw [hrow] at h
  exact h

end SectionFour

end ClassicalFPP
