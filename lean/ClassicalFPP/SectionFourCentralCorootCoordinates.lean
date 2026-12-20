import ClassicalFPP.SymplecticReindex
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.SectionFourCentralCommonRootWords

/-! Diagonal coordinates of the coroots of the central common Cartan. -/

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

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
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

variable (s : ℕ) (hs : 2 * s ≤ n)
local notation "a" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation "C" => centralCommonCoordinates s hs

/-- In the common Cartan coordinates the invariant form is a nonzero
scalar multiple of the ordinary diagonal pairing. -/
theorem centralCommonCartan_traceForm_coordinates (i : Fin n) (H T : a) :
    traceForm ℂ a g H T =
      (κ (symplecticAxisCoroot i) (symplecticAxisCoroot i)) *
        ∑ j, z H j * z T j := by
  have hT : C T.val = symplecticLevi (Matrix.diagonal (z T)) := by
    have hd : (C T.val).val.IsDiag := T.property
    have hu : (C T.val).val.toBlocks₁₂ = 0 := by
      ext i j
      exact hd Sum.inl_ne_inr
    have hl : (C T.val).val.toBlocks₂₁ = 0 := by
      ext i j
      exact hd Sum.inr_ne_inl
    rw [symplectic_compact_eq_Levi (I := Fin n) (C T.val) ⟨hu, hl⟩]
    apply congrArg symplecticLevi
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, centralCommonCartanCoordinates_apply]
      rfl
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hd (fun he ↦ h (Sum.inl.inj he))
  change killingForm ℂ g H.val T.val = _
  rw [← killingForm_of_equiv_apply C, hT, killingForm_symplecticDiagonal _ _ i]
  simp only [centralCommonCartanCoordinates_apply]

/-- In the mixed diagonal coordinates, a root with integer coefficient
row $w$ has coroot row $2w/\sum_i w_i^2$. -/
theorem centralCommonCartan_coroot_coordinates
    (i : Fin n) (β : (a).root) (w : Fin n → ℤ)
    (hw : ∀ H : a, β.1 H = integerCoordinateFunctional z w H) :
    z (IsKilling.coroot β.1) =
      fun j ↦ (2 / (∑ k, (w k : ℂ) ^ 2)) * (w j : ℂ) := by
  let c := κ (symplecticAxisCoroot i) (symplecticAxisCoroot i)
  let : IsKilling ℂ sp := (C).isKilling
  have hc : c ≠ 0 := killingForm_symplecticAxisCoroot_ne_zero i
  let d : ℂ := 2 * (β.1 ((IsKilling.cartanEquivDual a).symm β.1.toLinear))⁻¹
  let Hβ : a := IsKilling.coroot β.1
  have hcoord (j : Fin n) : z Hβ j = (d / c) * (w j : ℂ) := by
    let H : a := (z).symm (Pi.single j 1)
    have h := IsKilling.traceForm_coroot β.1 H
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at h
    change traceForm ℂ a g Hβ H = d * β.1 H at h
    rw [centralCommonCartan_traceForm_coordinates s hs i, hw, integerCoordinateFunctional_apply] at h
    rw [show z H = Pi.single j 1 from (z).apply_symm_apply _] at h
    have hj : c * z Hβ j = d * (w j : ℂ) := by
      simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] using h
    apply (mul_left_cancel₀ hc)
    rw [hj]
    field_simp
  have htwo : (2 : ℂ) = (d / c) * ∑ k, (w k : ℂ) ^ 2 := by
    have h := IsKilling.root_apply_coroot ((a).isNonZero_coe_root β)
    change β.1 Hβ = (2 : ℂ) at h
    rw [hw, integerCoordinateFunctional_apply] at h
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hcoord k]
    ring
  have hsquare : (∑ k, (w k : ℂ) ^ 2) ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at htwo
    norm_num at htwo
  have hscalar : d / c = 2 / (∑ k, (w k : ℂ) ^ 2) :=
    (eq_div_iff hsquare).mpr htwo.symm
  funext j
  rw [hcoord, hscalar]

end ClassicalFPP.SectionFour
