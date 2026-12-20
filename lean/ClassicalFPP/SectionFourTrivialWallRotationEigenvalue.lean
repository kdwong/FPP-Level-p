import ClassicalFPP.SectionFourTrivialWallRotationAcrossAxes
import ClassicalFPP.SectionFourTrivialWallWeylWeights
import ClassicalFPP.SectionFourCompactMatrixCovariance

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv CategoryTheory
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {r : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "I" => Fin (r + 1)
local notation "C" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "D" => matrixDiagonalLie (r + 1)
local notation "weight" β => (matrixRowWeight (r + 1) (fun i ↦ (β i : ℂ)) : D → ℂ)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (τ : CompactType C) : LieRingModule (Matrix I I ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix I I ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

/-- A rotation in any one matrix block is conjugate to the difference
of its two diagonal coordinates. Each rotation eigenvalue on a
compact subrepresentation therefore occurs among the corresponding
diagonal weight differences. -/
theorem matrixBlock_rotation_eigenvalue_mem
    (τ : CompactType C) (label : I → G)
    (U : Subrepresentation (matrixBlockPointRepresentation label τ.action))
    (i j : I) (hij : label i = label j) (hne : i ≠ j)
    (hspan : (⨆ β : I → ℤ, weightSpace (Vec τ) (weight β)) = ⊤)
    (z : U.toSubmodule) (hz : (z : Vec τ) ≠ 0) (c : ℂ)
    (he : Complex.I • originalCompactMatrixAction (r + 1) τ.action
      (Matrix.single j i (1 : ℂ) - Matrix.single i j 1) z = c • (z : Vec τ)) :
    ∃ β : I → ℤ, c = ((β j - β i : ℤ) : ℂ) ∧
      ∃ v ∈ U.toSubmodule, v ≠ 0 ∧ v ∈ weightSpace (Vec τ) (weight β) := by
  classical
  let α := originalCompactMatrixAction (r + 1) τ.action
  let ρ := matrixBlockPointRepresentation label τ.action
  let X : Matrix I I ℂ := Matrix.single j i 1 - Matrix.single i j 1
  let H : Matrix I I ℂ := Matrix.single i i 1 - Matrix.single j j 1
  obtain ⟨k,hk⟩ := exists_matrixBlockPoint_rotation_conjugation label i j hne hij
  let g := matrixBlockPointsEmbedding label k
  let v := ρ k⁻¹ (z : Vec τ)
  have hv : v ≠ 0 := by
    intro h
    apply hz
    have hh := congrArg (ρ k) h
    simpa only [v, Representation.self_inv_apply, map_zero] using hh
  have hvU : v ∈ U.toSubmodule := U.apply_mem_toSubmodule k⁻¹ z.property
  have hdiag : α H v = (-c) • v := by
    have hcov := originalCompactMatrixAction_conjugate_atPoint (r + 1) τ.action g⁻¹ X z
    change α ((g⁻¹).val * X * g.val) v = ρ k⁻¹ (α X z) at hcov
    have hk' : (g⁻¹).val * X * g.val = Complex.I • H := hk
    rw [hk', map_smul, LinearMap.smul_apply] at hcov
    have hh := congrArg (fun u : Vec τ ↦ Complex.I • u) hcov
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, ← map_smul] at hh
    change Complex.I • α X z = c • (z : Vec τ) at he
    rw [he, map_smul] at hh
    exact (neg_eq_iff_eq_neg.mp hh).trans (neg_smul _ _).symm
  obtain ⟨β, u, hu, hu₀, hβ, hc⟩ :=
    matrixBlockPointSubrepresentation_diagonal_eigenvalue_weight
      τ label U hspan i j (-c) v hvU hv hdiag
  refine ⟨β, ?_, u, hu, hu₀, hβ⟩
  simpa only [neg_neg, ← Int.cast_neg, neg_sub] using congrArg (fun s : ℂ ↦ -s) hc

end ClassicalFPP.SectionFour
