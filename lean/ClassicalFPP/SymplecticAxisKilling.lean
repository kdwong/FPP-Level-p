import SharedGK.Modules.Basic
import ClassicalFPP.SymplecticReindex
import ClassicalFPP.SectionFourSymplecticNoncompact
import ClassicalFPP.SectionFourSymplecticCartan
import ClassicalFPP.CartanGradingEigenspaces

/-! Pairing with a long coroot and the invariant form on a diagonal
symplectic Cartan. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

section SymplecticMatrix

variable {I : Type} [Fintype I] [LinearOrder I]

local notation "𝔰" => LieAlgebra.Symplectic.sp I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "κ" => killingForm ℂ 𝔰

/-- The diagonal coroot of the long root on a single symplectic axis. -/
def symplecticAxisCoroot (i : I) : 𝔰 := symplecticLevi (Matrix.single i i 1)

/-- Pairing with a long coroot is a scalar multiple of extraction of the
corresponding diagonal entry. The scalar is the square length of the
coroot. -/
theorem killingForm_symplecticAxisCoroot (X : 𝔰) (i : I) :
    κ X (symplecticAxisCoroot i) =
      X.val (.inl i) (.inl i) * κ (symplecticAxisCoroot i) (symplecticAxisCoroot i) := by
  let p : I ⊕ I := .inl i
  let q : I ⊕ I := .inr i
  let B : symmetricMatrices I := ⟨Matrix.single i i 1, by
    change (Matrix.single i i (1 : ℂ)).transpose = _
    rw [Matrix.transpose_single]⟩
  let E := symplecticUpper B
  let F := symplecticLower B
  let H := symplecticAxisCoroot i
  have hpq : p ≠ q := Sum.inl_ne_inr
  have hE : E.val = Matrix.single p q 1 := by
    ext a b
    cases a <;> cases b <;> simp [E, B, p, q, symplecticUpper, Matrix.single]
  have hF : F.val = Matrix.single q p 1 := by
    ext a b
    cases a <;> cases b <;> simp [F, B, p, q, symplecticLower, Matrix.single]
  have hEF : ⁅E, F⁆ = H := by
    apply Subtype.ext
    change Matrix.fromBlocks (0 : Matrix I I ℂ) B.val 0 0 * Matrix.fromBlocks 0 0 B.val 0 -
      Matrix.fromBlocks 0 0 B.val 0 * Matrix.fromBlocks 0 B.val 0 0 =
      symplecticLeviMatrix (Matrix.single i i 1)
    simp only [B, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.single_mul_single_same, mul_one, symplecticLeviMatrix, Matrix.transpose_single]
    ext (a | a) (b | b) <;> simp
  have hdiag (Y : 𝔰) : Y.val q q = -Y.val p p := by
    exact congrArg (fun A : Matrix I I ℂ ↦ A i i) (symplectic_diagonal_blocks Y)
  have hXY (Y : 𝔰) : (⁅Y, E⁆ : 𝔰).val p q = 2 * Y.val p p := by
    change (Y.val * E.val - E.val * Y.val) p q = _
    rw [hE, Matrix.sub_apply, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, hdiag]
    ring
  have hFF (Y : 𝔰) : ⁅F, ⁅F, Y⁆⁆ = (-2 * Y.val p q : ℂ) • F := by
    have hF₂ : F.val * F.val = 0 := by
      rw [hF, Matrix.single_mul_single_of_ne 1 q p q hpq]
    have hFYF : F.val * Y.val * F.val = Y.val p q • F.val := by
      rw [hF, Matrix.single_mul_mul_single]
      simp [Matrix.smul_single, smul_eq_mul]
    apply Subtype.ext
    change F.val * (F.val * Y.val - Y.val * F.val) -
      (F.val * Y.val - Y.val * F.val) * F.val = (-2 * Y.val p q : ℂ) • F.val
    calc
      _ = (F.val * F.val) * Y.val + Y.val * (F.val * F.val) -
          (F.val * Y.val * F.val + F.val * Y.val * F.val) := by noncomm_ring
      _ = _ := by rw [hF₂, hFYF, zero_mul, mul_zero]; module
  have hFE : ⁅F, ⁅F, E⁆⁆ = (-2 : ℂ) • F := by
    rw [hFF, hE]
    simp
  have hFpair (Y : 𝔰) : κ Y F = Y.val p q * κ E F := by
    have he : κ ⁅F, ⁅F, Y⁆⁆ E = κ Y ⁅F, ⁅F, E⁆⁆ := by
      change LieModule.traceForm ℂ 𝔰 𝔰 ⁅F, ⁅F, Y⁆⁆ E = _
      rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_apply_lie_apply', neg_neg]
    rw [hFF, hFE, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      LieModule.traceForm_comm ℂ 𝔰 𝔰 F E] at he
    linear_combination he / 2
  have hHpair (Y : 𝔰) : κ Y H = (2 * Y.val p p) * κ E F := by
    rw [← hEF]
    change LieModule.traceForm ℂ 𝔰 𝔰 Y ⁅E, F⁆ = _
    rw [← LieModule.traceForm_apply_lie_apply]
    change κ ⁅Y, E⁆ F = _
    rw [hFpair, hXY]
  have hH : H.val p p = 1 := by simp [H, p, symplecticAxisCoroot, symplecticLevi,
    symplecticLeviMatrix]
  change κ X H = X.val p p * κ H H
  rw [hHpair X, hHpair H, hH]
  ring

theorem killingForm_symplecticAxisCoroot_ne_zero [IsKilling ℂ 𝔰] (i : I) :
    κ (symplecticAxisCoroot i) (symplecticAxisCoroot i) ≠ 0 := by
  intro h
  have hz : symplecticAxisCoroot i = 0 :=
    (IsKilling.killingForm_nondegenerate ℂ 𝔰).1 _ (by
      intro X
      change LieModule.traceForm ℂ 𝔰 𝔰 (symplecticAxisCoroot i) X = 0
      rw [LieModule.traceForm_comm]
      change κ X (symplecticAxisCoroot i) = 0
      rw [killingForm_symplecticAxisCoroot, h, mul_zero])
  simpa [symplecticAxisCoroot, symplecticLevi, symplecticLeviMatrix] using
    congrArg (fun X : 𝔰 ↦ X.val (.inl i) (.inl i)) hz

end SymplecticMatrix

variable {n : ℕ}

local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "κ" => killingForm ℂ sp

private def symplecticLieReindex (σ : Equiv.Perm (Fin n)) : sp ≃ₗ⁅ℂ⁆ sp := by
  let F := symplecticCoordinateReindex (S := ℂ) σ
  let f := F.toLieEquiv
  have hF (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
      F X ∈ sp ↔ X ∈ sp := by
    change F X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ) ↔
      X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ)
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    have hJ : F (Matrix.J (Fin n) ℂ) = Matrix.J (Fin n) ℂ := symplecticCoordinateReindex_J σ
    change (F X).transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -(F X) ↔
      X.transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -X
    have he : (F X).transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -(F X) ↔
        F (X.transpose * Matrix.J (Fin n) ℂ) = F (Matrix.J (Fin n) ℂ * -X) := by
      simp only [map_mul, map_neg, hJ, show F X.transpose = (F X).transpose from rfl]
    rw [he, F.injective.eq_iff]
  apply f.ofSubalgebras sp sp
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact (hF Y).mpr hY
  · intro hX
    refine ⟨f.symm X, (hF (f.symm X)).mp ?_, f.apply_symm_apply X⟩
    change f (f.symm X) ∈ sp
    rwa [f.apply_symm_apply]

private theorem killingForm_symplecticAxisCoroot_square_eq (i j : Fin n) :
    κ (symplecticAxisCoroot i) (symplecticAxisCoroot i) =
      κ (symplecticAxisCoroot j) (symplecticAxisCoroot j) := by
  let σ := Equiv.swap i j
  let f := symplecticLieReindex σ
  have hf : f (symplecticAxisCoroot i) = symplecticAxisCoroot j := by
    apply Subtype.ext
    change symplecticCoordinateReindex σ (symplecticAxisCoroot i).val =
      (symplecticAxisCoroot j).val
    have hσ : σ i = j := Equiv.swap_apply_left i j
    have he (a : Fin n) : i = σ.symm a ↔ j = a := by
      rw [eq_comm (a := i), Equiv.symm_apply_eq, hσ, eq_comm (a := a)]
    change Matrix.reindex (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ)
      (symplecticLeviMatrix (Matrix.single i i 1)) =
      symplecticLeviMatrix (Matrix.single j j 1)
    ext (a | a) (b | b) <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, symplecticLeviMatrix,
        Matrix.single, Matrix.transpose_apply, he]
  rw [← killingForm_of_equiv_apply f (symplecticAxisCoroot i) (symplecticAxisCoroot i), hf]

theorem killingForm_symplecticDiagonal (X : sp) (a : Fin n → ℂ) (i : Fin n) :
    κ X (symplecticLevi (Matrix.diagonal a)) =
      (κ (symplecticAxisCoroot i) (symplecticAxisCoroot i)) *
        ∑ j, X.val (.inl j) (.inl j) * a j := by
  have hdiag : symplecticLevi (Matrix.diagonal a) = ∑ j, a j • symplecticAxisCoroot j := by
    rw [← Matrix.sum_single_eq_diagonal, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change symplecticLevi (Matrix.single j j (a j)) =
      a j • symplecticLevi (Matrix.single j j 1)
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hdiag, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, killingForm_symplecticAxisCoroot,
    killingForm_symplecticAxisCoroot_square_eq j i]
  ring

end ClassicalFPP.SectionFour
