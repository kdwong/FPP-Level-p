import SharedGK.Modules.Basic
import AlgebraicFPP.RealFinalReflection
import ClassicalFPP.SectionNineRealRoots

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable (M : Matrices D (m+1) false)

/-- The involution induced on the compact Cartan by interchanging
the isotropic lines in the last real plane. -/
def lastCartan : D.h ≃ₗ[ℂ] D.h :=
  (M.q.trans lastSign).trans M.q.symm

theorem lastCartan_apply (H : D.h) : M.q (M.lastCartan H) = lastSign (M.q H) :=
  M.q.apply_symm_apply _

theorem lastCartan_weight (κ : Fin (m+1) → ℕ) (H : D.h) :
    weight M.q (TypeC.row κ) (M.lastCartan H) =
      rowWeight (D := D) M.e (negative κ) H := by
  rw [weight_eval, M.lastCartan_apply]
  simp only [rowWeight, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have he : M.e i H = M.q H i := rfl
  rw [he, lastSign_apply]
  by_cases h : i = Fin.last m <;> simp [negative, TypeC.row, h]

/-- Negating the last coordinate permutes the positive roots of
type D, even when the element specifying the chamber has a
nonzero final coordinate. -/
theorem positive_lastCartan (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re) :
    0 < (α.1 (M.lastCartan D.positiveElement)).re := by
  obtain ⟨z,b,hz,hα⟩ := M.positive_root 0 α ha
  change 0 < ((α.1.toLinear : Module.Dual ℂ D.h) (M.lastCartan D.positiveElement)).re
  rw [hα]
  have h (i j : Fin (m+1)) (hij : i < j) :
      (M.q D.positiveElement j).re < (M.q D.positiveElement i).re ∧ i ≠ Fin.last m :=
    ⟨M.order hij, ne_of_lt (hij.trans_le (Fin.le_last j))⟩
  cases hz with
  | short i ho => cases ho
  | diff i j hij =>
    rw [map_sub, LinearMap.sub_apply, M.axis_eval, M.axis_eval, M.lastCartan_apply,
      lastSign_apply, lastSign_apply, if_neg (h i j hij).2]
    split <;> simp only [Complex.sub_re, Complex.neg_re] <;> linarith [(h i j hij).1, M.nonneg j]
  | sum i j hij =>
    rw [map_add, LinearMap.add_apply, M.axis_eval, M.axis_eval, M.lastCartan_apply,
      lastSign_apply, lastSign_apply, if_neg (h i j hij).2]
    split <;> simp only [Complex.add_re, Complex.neg_re] <;> linarith [(h i j hij).1, M.nonneg j]

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
