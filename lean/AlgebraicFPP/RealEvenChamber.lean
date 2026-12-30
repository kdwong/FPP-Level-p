import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalAxes

/-! A defining element for the compact positive system fixed by the last reflection. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

variable (M : Matrices D (m+1) false)

private def centeredOrder (i : Fin (m+1)) : ℝ := ((m - i.val : ℕ) : ℝ)

private theorem centered_anti : StrictAnti (centeredOrder (m := m)) := by
  intro i j h
  unfold centeredOrder
  exact_mod_cast (show m - j.val < m - i.val by omega)

def centeredElement : D.h := TypeC.diag M.q centeredOrder

theorem centered_positive (α : D.h.root) (ha : 0 < (α.val D.positiveElement).re) :
    0 < (α.val M.centeredElement).re := by
  obtain ⟨w,k,hw,he⟩ := M.positive_root 0 α ha
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) (TypeC.diag M.q centeredOrder)).re
  rw [he,weight_real]
  cases hw with
  | diff i j h =>
    rw [sub_dotProduct,dotProduct_comm (axis i),dotProduct_comm (axis j),dot_axis,dot_axis]
    exact sub_pos.mpr (centered_anti h)
  | sum i j h =>
    rw [add_dotProduct,dotProduct_comm (axis i),dotProduct_comm (axis j),dot_axis,dot_axis]
    have h₀ : 0 ≤ centeredOrder j := by unfold centeredOrder; positivity
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_lt h₀ (centered_anti h)) h₀
  | short i h => contradiction

theorem centered_regular (α : D.h.root) : (α.val M.centeredElement).re ≠ 0 := by
  rcases (D.regular α).lt_or_gt with hn|hp
  · obtain ⟨β,hβ⟩ := BottomLayerCartan.exists_opposite_compactRoot α
    have he (X : D.h) : (β.val X).re = -(α.val X).re := by
      change ((β.val.toLinear : Module.Dual ℂ D.h) X).re = _
      rw [hβ,LinearMap.neg_apply,Complex.neg_re]
      rfl
    have ht := M.centered_positive β (by rw [he]; exact neg_pos.mpr hn)
    rw [he] at ht
    exact (neg_pos.mp ht).ne
  · exact (M.centered_positive α hp).ne'

/-- The same compact Cartan and norm with the final coordinate of
the chamber element set equal to zero. -/
def centeredData : CompactWeightData P :=
  { D with positiveElement := M.centeredElement, regular := M.centered_regular }

theorem centered_norm (hD : D.HasKillingNorm) : M.centeredData.HasKillingNorm := hD

def centered : Matrices M.centeredData (m+1) false where
  phi := M.phi
  injective := M.injective
  units := M.units
  theta := M.theta
  q := M.q
  diagonal := M.diagonal
  order := by
    change StrictAnti fun i ↦ (M.q (TypeC.diag M.q centeredOrder) i).re
    simpa only [TypeC.diag,LinearEquiv.apply_symm_apply,Complex.ofReal_re] using
      (centered_anti (m := m))
  nonneg i := by
    change 0 ≤ (M.q (TypeC.diag M.q centeredOrder) i).re
    simp [TypeC.diag,centeredOrder]

theorem centered_last : M.centered.q M.centeredData.positiveElement (Fin.last m) = 0 := by
  change M.q (TypeC.diag M.q centeredOrder) (Fin.last m) = 0
  simp [TypeC.diag,centeredOrder]

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
