import AlgebraicFPP.Symplectic.CompactOrbit
import AlgebraicFPP.Symplectic.PieriHighest

/-! A vector annihilated by the strict upper algebra is fixed by the
entire upper unipotent group. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

open private upper_deriv from AlgebraicFPP.Symplectic.PieriHighest

private theorem upper_translate (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) (t : ℝ) :
    ∃ (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ i j, ¬ i < j → Y i j = 0),
      ∀ s, compactUpperCurve X hX (t+s) = compactUpperCurve X hX t * compactUpperCurve Y hY s := by
  let u := compactUpperCurve X hX t
  letI : Invertible u.val := u.invertible
  have hu : BlockTriangular u.val id :=
    fun {_ _} hij ↦ (compactUpperCurve_unipotent X hX t).2 _ _ hij
  have hi : BlockTriangular (u⁻¹).val id := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular hu
  let Y := (u⁻¹).val * X
  have hY : ∀ i j, ¬ i < j → Y i j = 0 := by
    intro i j h
    rw [show Y = (u⁻¹).val * X from rfl,mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k < i
    · rw [hi hk,zero_mul]
    rw [hX k j (fun h' ↦ h (lt_of_le_of_lt (le_of_not_gt hk) h')),mul_zero]
  refine ⟨Y,hY,?_⟩
  intro s
  apply Units.ext
  change 1 + ((↑(t+s) : ℂ) • X) = u.val * (1 + (s : ℂ) • Y)
  have he : u.val * Y = X := by
    change u.val * (u.inv * X) = X
    rw [← mul_assoc,u.val_inv,one_mul]
  rw [mul_add,mul_one,mul_smul_comm,he,Complex.ofReal_add,add_smul,← add_assoc]
  rfl

private theorem strict_upper_annihilates {m : ℕ} (c : RationalRepresentation A[n] (V[m]))
    (v : V[m]) (hu : ∀ i j : Fin n, i < j →
      originalCompactMatrixAction n c (Matrix.single i j 1) v = 0)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ i j, ¬ i < j → Y i j = 0) :
    originalCompactMatrixAction n c Y v = 0 := by
  have he : Y = ∑ i, ∑ j, Y i j • Matrix.single i j 1 := by
    have hs (i j : Fin n) :
        Y i j • Matrix.single i j (1 : ℂ) = Matrix.single i j (Y i j) := by
      ext k l
      simp [Matrix.single_apply]
    simp_rw [hs]
    exact Matrix.matrix_eq_sum_single Y
  rw [he,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply]
  by_cases h : i < j
  · rw [hu i j h,smul_zero]
  rw [hY i j h,zero_smul]

theorem orbit_unipotent {m : ℕ} (c : RationalRepresentation A[n] (V[m])) (v : V[m])
    (hu : ∀ i j : Fin n, i < j → originalCompactMatrixAction n c (Matrix.single i j 1) v = 0)
    (g : G[n]) (hg : UnitaryCompactCoordinates.IsUpperUnipotent g) :
    act c g v = v := by
  let X := g.val - 1
  have hX : ∀ i j, ¬ i < j → X i j = 0 := by
    intro i j h
    change (g.val - 1) i j = 0
    rw [Matrix.sub_apply,Matrix.one_apply]
    rcases (le_of_not_gt h).eq_or_lt with h'|h'
    · subst j
      rw [hg.1,if_pos rfl,sub_self]
    rw [hg.2 i j h',if_neg (ne_of_gt h'),sub_self]
  have eq : compactUpperCurve X hX 1 = g := by
    apply Units.ext
    change 1 + (((1 : ℝ) : ℂ) • (g.val - 1)) = g.val
    rw [Complex.ofReal_one,one_smul,add_comm,sub_add_cancel]
  let f (t : ℝ) := act c (compactUpperCurve X hX t) v
  have he : f 1 = f 0 := by
    apply constant_on_translates
    intro t
    obtain ⟨Y,hY,hy⟩ := upper_translate X hX t
    have h := nativeCompactCurve_orbit_hasDerivAt n _ (compactUpperCurve_smooth Y hY)
      (compactUpperCurve_zero Y hY) _ (upper_deriv Y hY) c v
    rw [strict_upper_annihilates c v hu Y hY] at h
    refine ⟨fun s ↦ act c (compactUpperCurve Y hY s) v,act c (compactUpperCurve X hX t),h,?_⟩
    intro s
    unfold f
    rw [hy,act_mul]
  simpa only [f,eq,compactUpperCurve_zero,act_one] using he

end ClassicalFPP.UnitaryPieri
