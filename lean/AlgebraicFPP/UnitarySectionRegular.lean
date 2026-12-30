import AlgebraicFPP.UnitarySectionOrbit
import AlgebraicFPP.UnitarySectionSquare
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The section together with the tangent to a regular orbit spans the entire complement. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- A regular point has pairwise distinct nonzero squared coordinates. -/
theorem regular_coordinates (J : Type) [Fintype J] :
    ∃ x : J → ℂ, (∀ i, x i ≠ 0) ∧ Function.Injective (fun i ↦ x i ^ 2) := by
  let h (i : J) := (((Fintype.equivFin J i).val + 1 : ℕ) : ℂ)
  choose x hx using fun i ↦ IsAlgClosed.exists_pow_nat_eq (h i) zero_lt_two
  refine ⟨x,fun i hi ↦ ?_,fun i j he ↦ ?_⟩
  · have hn : h i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact hn ((hx i).symm.trans (by rw [hi]; norm_num))
  have ht : h i = h j := (hx i).symm.trans (he.trans (hx j))
  exact (Fintype.equivFin J).injective (Fin.ext
    (Nat.succ.inj (Nat.cast_injective (R := ℂ) ht)))

namespace Frame
variable (T : Frame s J) (x : J → ℂ)
local notation "z" => (fun i : J ↦ x i ^ 2)

/-- When the squared eigenvalues are different, the anticommutator
with the regular point gives a compact element whose bracket with
that point is a nonzero multiple of the required matrix unit. -/
theorem off_pair_mem (i j : I) (hij : s i ≠ s j)
    (h : T.values (z) i ≠ T.values (z) j) :
    single i j (1 : ℂ) ∈ T.orbitSum x := by
  let Y : M := single i j 1
  let H := T.sectionMap x
  have hy : Y ∈ tangent s := single_tangent _ _ hij _
  have hh : H ∈ tangent s := T.sectionMap_mem x
  have he : ⁅Y*H + H*Y,H⁆ = (T.values (z) j - T.values (z) i) • Y := by
    have hu : ⁅Y*H + H*Y,H⁆ = Y*H^2-H^2*Y := by
      simp only [Ring.lie_def,sq,add_mul,mul_add,mul_assoc]
      abel
    rw [hu,show H ^ 2 = Matrix.diagonal (T.values (z)) from
      (T.section_square x).trans (T.pairedDiagonal_eq _)]
    ext k l
    rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
    by_cases hk : i = k <;> by_cases hl : j = l <;> simp [Y,Matrix.single_apply,hk,hl]
  have hw := T.orbit_mem x _ ((compact s).add_mem (tangent_mul hy hh) (tangent_mul hh hy))
  rw [he] at hw
  have hu := (T.orbitSum x).smul_mem (T.values (z) j - T.values (z) i)⁻¹ hw
  rw [inv_smul_smul₀ (sub_ne_zero.mpr h.symm)] at hu
  exact hu

theorem matched_mem (hx : ∀ i, x i ≠ 0) (hd : Function.Injective (z))
    (i j : I) (hij : s i ≠ s j) (h : T.values (z) i = T.values (z) j) :
    single i j (1 : ℂ) ∈ T.orbitSum x := by
  have hn (k : I) : k ∈ Set.range T.axis ↔ T.values (z) k ≠ 0 := by
    constructor
    · rintro ⟨a,rfl⟩
      rw [T.values_axis]
      exact pow_ne_zero _ (hx _)
    exact fun h₀ ↦ Classical.byContradiction fun h' ↦ h₀ (T.values_zero _ _ h')
  have h₀ := T.maximal i j hij
  rw [hn,hn,h,or_self] at h₀
  obtain ⟨a,rfl⟩ := (hn i).mpr (h ▸ h₀)
  obtain ⟨b,rfl⟩ := (hn j).mpr h₀
  rw [T.values_axis,T.values_axis] at h
  rw [T.side,T.side] at hij
  have he : b = other a := Prod.ext (hd h).symm
    ((show ∀ u v : Bool, u ≠ v → v = (!u) by decide) _ _ hij)
  rw [he]
  exact T.root_mem x hx a

theorem regular_section (hx : ∀ i, x i ≠ 0) (hd : Function.Injective (z))
    (X : M) (hX : X ∈ tangent s) :
    ∃ y : J → ℂ, ∃ A : compact s, X = T.sectionMap y + ⁅(compact s).incl A,T.sectionMap x⁆ := by
  change X ∈ T.orbitSum x
  rw [Matrix.matrix_eq_sum_single X]
  refine (T.orbitSum x).sum_mem fun i _ ↦ (T.orbitSum x).sum_mem fun j _ ↦ ?_
  by_cases h : s i = s j
  · rw [hX _ _ h,Matrix.single_zero]
    exact (T.orbitSum x).zero_mem
  have hi : single i j (1 : ℂ) ∈ T.orbitSum x := by
    rcases eq_or_ne (T.values (z) i) (T.values (z) j) with he|he
    · exact T.matched_mem x hx hd i j h he
    exact T.off_pair_mem x i j h he
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using (T.orbitSum x).smul_mem (X i j) hi

end Frame
end UnitarySection

end ClassicalFPP
