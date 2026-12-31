import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockCircles
import AlgebraicFPP.PlaneWallProjection

/-! The four-dimensional summand at a signed equality of two planes. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open OrdinaryInduction
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    {y : Fin r → ℝ} {t : ℝ}


open SectionSeven.PlaneExchange
variable {σ : Fin r → ℝ} (hd : i ≠ k)
    (S : Signed R Q (fun x ↦ (σ x.1:ℂ)))
local notation "W" => (Signed.four (σ := fun n ↦ (σ n:ℂ)) R S hd).pair.frame

structure PairAt (y σ : Fin r → ℝ) (t : ℝ) (i k : Fin r) : Prop where
  nz : t ≠ 0
  pair : ∀ j, |y j| = |t| ↔ j = i ∨ j = k
  first : y i / t = σ i
  second : y k / t = σ k

theorem four_part (p : PairAt y σ t i k) : (W).gl 1 = R.grade (part t ∘ y) := by
  rw [four_scalar (σ := fun n ↦ (σ n:ℂ)),grade,←Finset.sum_subset (Finset.subset_univ ({i,k} : Finset (Fin r))) _]
  · rw [Finset.sum_pair hd,Function.comp_apply,Function.comp_apply,
      show part t (y i) = σ i from (if_pos ((p.pair i).mpr (Or.inl rfl))).trans p.first,
      show part t (y k) = σ k from (if_pos ((p.pair k).mpr (Or.inr rfl))).trans p.second]
  intro j _ hj
  have hn : |y j| ≠ |t| := fun h ↦ hj (by simpa using (p.pair j).mp h)
  simp [part,hn]

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (hi : Function.Injective L)

include hi in
theorem four_inside (p : PairAt y σ t i k)
    (hc : ∀ Y, (∃ U, L U = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅R.grade y,Y⁆ = 0)
    (hG : R.grade y ∈ skewAdjointMatricesLieSubalgebra Q) :
    Inside L (W) := by
  have h := R.four_part hd S p
  have hu := R.part_cut (y := y) p.nz
  rw [←h] at hu
  exact inside L (W) hG hi hc (fun Y hy ↦ by rw [h];exact R.part_commute _ _ hy) hu.1 hu.2

theorem four_disjoint {n : Fin r} (hn : n ≠ i) (hk : n ≠ k) :
    (W).gl 1 * R.circle n = 0 ∧ R.circle n * (W).gl 1 = 0 := by
  obtain ⟨hi,hi'⟩ := R.circle_disjoint hn.symm
  obtain ⟨hk,hk'⟩ := R.circle_disjoint hk.symm
  rw [four_scalar (σ := fun n ↦ (σ n:ℂ))]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    hi,hi',hk,hk',smul_zero,zero_add,and_self]

#print axioms four_inside
end PairedLines
end ClassicalFPP.OrdinaryGrading
