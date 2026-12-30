import SharedGK.Modules.Basic
import ClassicalFPP.SymplecticAxisKilling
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
