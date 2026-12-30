import AlgebraicFPP.UnitaryAngularIsotypic

/-! Propagation from a single off-diagonal entry by compact brackets. -/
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
local notation "B₀" => ℂ ⊗[ℝ] A
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)

variable {ν : UnitaryWeight p q}
    {f : (UnitaryMatrixLie p q) →ₗ[ℂ] (F.representation d).V} {a b : Fin (p+q)}

/-- All matrix units in the same off-diagonal rectangle have images
in the same compact isotypic subspace. -/
theorem AngularMap.rectangle (hf : AngularMap C d f) (hν : ν.IsDominantIntegral)
    (hab : row p q a ≠ row p q b)
    (h : f (single a b 1) ∈ F.weightSpace d ν hν)
    (u v : I) (hu : row p q u = row p q a) (hv : row p q v = row p q b) :
    f (single u v 1) ∈ F.weightSpace d ν hν := by
  have hbu : b ≠ u := fun e ↦ hab (hu.symm.trans (congrArg _ e.symm))
  have hvu : v ≠ u := fun e ↦ hab (hu.symm.trans ((congrArg _ e.symm).trans hv))
  have h₁ := hf.bracket_mem hν (compact_single u a hu) h
  rw [Ring.lie_def,single_mul_single_same,one_mul,
    single_mul_single_of_ne _ _ _ _ hbu _,sub_zero] at h₁
  have h₂ := hf.bracket_mem hν (compact_single b v hv.symm) h₁
  rw [Ring.lie_def,single_mul_single_of_ne _ _ _ _ hvu _,
    single_mul_single_same,one_mul,zero_sub,map_neg] at h₂
  simpa only [neg_neg] using (F.weightSpace d ν hν).neg_mem h₂

theorem AngularMap.rectangle_mem (hf : AngularMap C d f) (hν : ν.IsDominantIntegral)
    (hab : row p q a ≠ row p q b)
    (h : f (single a b 1) ∈ F.weightSpace d ν hν)
    (Z : M) (hz : ∀ i j, Z i j ≠ 0 →
      row p q i = row p q a ∧ row p q j = row p q b) :
    f Z ∈ F.weightSpace d ν hν := by
  rw [Matrix.matrix_eq_sum_single Z,map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h' : Z i j = 0
  · rw [h',single_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨hi,hj⟩ := hz i j h'
  have e := (F.weightSpace d ν hν).smul_mem (Z i j) (hf.rectangle hν hab h i j hi hj)
  rwa [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] at e

end UnitaryMatrixCoordinates

end ClassicalFPP
