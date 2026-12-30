import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The effect of an actual coordinate permutation on a native compact weight vector. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.GeneralLinear
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The general linear point of a permutation matrix. -/
def lemma47PermutationUnit {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) :
    Matrix.GeneralLinearGroup I ℂ where
  val := σ.permMatrix ℂ
  inv := (σ⁻¹).permMatrix ℂ
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private theorem permutation_unit_diagonal {I : Type*} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
    (z : I → ℂ) :
    ((lemma47PermutationUnit σ)⁻¹).val * Matrix.diagonal z * (lemma47PermutationUnit σ).val =
      Matrix.diagonal (fun i ↦ z (σ.symm i)) := by
  change (σ⁻¹).permMatrix ℂ * Matrix.diagonal z * σ.permMatrix ℂ = _
  apply Matrix.ext
  intro i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Equiv.Perm.inv_def, Matrix.diagonal_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, σ.symm.injective.eq_iff]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "I" => Fin n
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points

/-- An original compact point with a permutation matrix sends a weight
vector to the permuted weight space. -/
theorem lemma47OriginalDiagonalWeight_perm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) (β : I → ℤ) (v : V)
    (hv : ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (p : WithConv (A →ₐ[ℂ] ℂ)) (σ : Equiv.Perm I) (hp : (N p).val = σ.permMatrix ℂ) :
    ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) (atPoint p.ofConv c v) =
      (β (σ i) : ℂ) • atPoint p.ofConv c v := by
  let g := lemma47PermutationUnit σ
  have hpg : N p = g := Units.ext hp
  have hp' : p = lemma47NativePointOfMatrix n g := by
    apply lemma47NativePoint_injective n
    exact hpg.trans (lemma47NativePointOfMatrix_apply n g).symm
  rw [hp']
  apply lemma47OriginalDiagonalWeight_of_atPoint n c (β ∘ σ)
  intro z
  let q := toConv (lemma47NativeDiagonalPoint n z)
  have hq : (N q).val = Matrix.diagonal fun i ↦ (z i : ℂ) :=
    (lemma47NativeCompactHopfEquiv_atPoint n q).symm.trans (lemma47NativeDiagonalPoint_matrix n z)
  have he : (g⁻¹ * N q * g).val = Matrix.diagonal fun i ↦ (z (σ.symm i) : ℂ) := by
    change (g⁻¹).val * (N q).val * g.val = _
    rw [hq]
    exact permutation_unit_diagonal σ fun i ↦ (z i : ℂ)
  have h := lemma47OriginalDiagonalWeight_inFrame n c β v hv g q (z ∘ σ.symm) he
  have hs := Equiv.prod_comp σ (fun i ↦ (((z (σ.symm i)) ^ β i : ℂˣ) : ℂ))
  simp only [σ.symm_apply_apply] at hs
  exact h.trans (congrArg (fun a : ℂ ↦ a • atPoint (lemma47NativePointOfMatrix n g).ofConv c v) hs.symm)

end ClassicalFPP.SectionFour
