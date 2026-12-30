import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneReflection
import AlgebraicFPP.RealEvenChamber
import ClassicalFPP.SectionNineEvenSeries

/-! The two choices of the last plane in an even orthogonal compact Cartan. -/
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
local notation "J₀" => Fin 0 ⊕ Fin (m+1) ⊕ Fin (m+1)

/-- Reflect the last isotropic plane and keep the compact positive system. -/
def reflect (h : M.q D.positiveElement (Fin.last m) = 0) :
    Matrices D (m+1) false where
  phi := (Matrix.reindexLieEquiv (lastPermutation (m := m)).symm).toLieHom.comp M.phi
  injective := (Matrix.reindexLieEquiv (lastPermutation (m := m)).symm).injective.comp M.injective
  units i j hij := by
    obtain ⟨X,hX⟩ := M.units (lastPermutation i) (lastPermutation j)
      ((lastPermutation (m := m)).injective.ne hij)
    refine ⟨X,?_⟩
    change Matrix.reindexLieEquiv (lastPermutation (m := m)).symm (M.phi X) = _
    rw [hX,lastPermutation_unit]
  theta X i j := by
    change M.phi (complexificationLieEquiv P.theta X) (lastPermutation i) (lastPermutation j) =
      -M.phi X (lastPermutation (opposite (odd := false) j)) (lastPermutation (opposite (odd := false) i))
    rw [M.theta,lastPermutation_opposite,lastPermutation_opposite]
  q := M.q.trans lastSign
  diagonal Y := by
    change Matrix.reindexLieEquiv (lastPermutation (m := m)).symm (M.phi (Y : P.k)) =
      Matrix.diagonal (entries (odd := false) (lastSign (M.q Y)))
    rw [M.diagonal,lastPermutation_diag]
  order := by
    change StrictAnti fun i ↦ (lastSign (M.q D.positiveElement) i).re
    rw [lastSign_fixed h]
    exact M.order
  nonneg i := by
    change 0 ≤ (lastSign (M.q D.positiveElement) i).re
    rw [lastSign_fixed h]
    exact M.nonneg i

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem reflected_axis (h : M.q D.positiveElement (Fin.last m) = 0)
    (i j : Fin (m+1)) :
    (M.reflect h).q (M.axes i) j =
      if j = Fin.last m then -(if i = j then 1 else 0) else (if i = j then 1 else 0) := by
  change lastSign (M.q (M.axes i)) j = _
  rw [lastSign_apply,M.axes_apply]


/-- The negative orientation becomes the ordinary row in the reflected coordinates. -/
theorem reflected_row (h : M.q D.positiveElement (Fin.last m) = 0)
    (μ : Fin (m+1) → ℕ) :
    rowWeight (D := D) M.e (negative μ) = weight (M.reflect h).q (TypeC.row μ) := by
  apply M.axes.ext
  intro i
  have he (j : Fin (m+1)) : M.e j (M.axes i) = if i = j then 1 else 0 :=
    M.axes_apply i j
  simp only [rowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases hi : i = Fin.last m
  · have hx : M.axes i = -(M.reflect h).axes i := by
      apply (M.reflect h).q.injective
      funext j
      rw [M.reflected_axis,map_neg,Pi.neg_apply,(M.reflect h).axes_apply]
      by_cases hj : j = Fin.last m
      · simp [hi,hj]
      · simp [hi,hj,Ne.symm hj]
    rw [hx,map_neg,(M.reflect h).weight_axes]
    simp [negative,hi,TypeC.row]
  · have hx : M.axes i = (M.reflect h).axes i := by
      apply (M.reflect h).q.injective
      funext j
      rw [M.reflected_axis,(M.reflect h).axes_apply]
      by_cases hj : j = Fin.last m <;> simp [hj,hi]
    rw [hx,(M.reflect h).weight_axes]
    simp [negative,hi,TypeC.row]

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
