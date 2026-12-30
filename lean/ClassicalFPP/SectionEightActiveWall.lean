import ClassicalFPP.SectionEightActiveAxes
import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.SectionEightWallHeights

/-! The compact stabilizer of an exchange wall fixes the sum of the two
split axes and the sum of their compact coroots. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
variable (d : Fin r → ℝ) (hd₀ : ∀ j, 0 ≤ d j)
  (he : ∀ j, d j = d a ↔ j = a ∨ j = b) (ha : 0 < d a)
  (hfix : (atPoint p P.adjoint) (C.blockElement hd d) = C.blockElement hd d)

include hA hK hab hd₀ he ha hfix in
theorem active_wall_fixed : σ (A₀) = A₀ ∧ σ (T₀) = T₀ := by
  let y (j : Fin r) := (if j = a then (1:ℂ) else 0) + (if j = b then 1 else 0)
  have hy' (j : Fin r) : y j = if d j = d a then 1 else 0 := by
    simp only [he]
    by_cases h : j = a
    · simp [y,h,hab]
    simp [y,h]
  have hy (i j) (h : d i = d j) : y i = y j := by rw [hy',hy',h]
  have hz (j) (h : d j = 0) : y j = 0 := by rw [hy',h,if_neg ha.ne]
  have hsum (X : Fin r → 𝔤) : (∑ i, y i • X i) = X a + X b := by
    simp [y,add_smul,Finset.sum_add_distrib,ite_smul]
  obtain ⟨h₁,h₂⟩ := C.point_fixes_blocks hd d hd₀ y hy hz hA hK p hfix
  rw [hsum] at h₁ h₂
  constructor
  · have h : A₀ = (E₀) + (F₀) := by unfold splitAxis; abel
    rw [h,map_add,h₁,h₂]
  rw [← C.active_coroot_bracket hd a b hab,atPoint_lie p P.adjoint P.preservesBracket,h₁,h₂]

include hA hK hd₀ hfix in
theorem spectator_wall_fixed (j : Fin r) (hj : 0 < d j)
    (hu : ∀ k, d k = d j → k = j) : σ (C.splitAxis hd j) = C.splitAxis hd j := by
  let y (k : Fin r) := if k = j then (1:ℂ) else 0
  have hy (k l) (h : d k = d l) : y k = y l := by
    have he : k = j ↔ l = j :=
      ⟨fun h' ↦ hu _ (h.symm.trans (congrArg d h')),fun h' ↦ hu _ (h.trans (congrArg d h'))⟩
    simp only [y,he]
  have hz (k) (h : d k = 0) : y k = 0 := by
    apply if_neg
    intro hk
    rw [hk] at h
    exact hj.ne' h
  have hsum (X : Fin r → 𝔤) : (∑ i, y i • X i) = X j := by simp [y,ite_smul]
  obtain ⟨h₁,h₂⟩ := C.point_fixes_blocks hd d hd₀ y hy hz hA hK p hfix
  rw [hsum] at h₁ h₂
  rw [splitAxis,map_add,h₁,h₂]

end ClassicalFPP.SectionEight.StarCoordinates

namespace ClassicalFPP.SectionEight

theorem exchange_pair_fibre {r : ℕ} (i : Fin r) (j : Fin (r+1)) :
    exchangeHeight i j = exchangeHeight i i.castSucc ↔ j = i.castSucc ∨ j = i.succ := by
  rw [exchangeHeight_eq_iff]
  by_cases h : j = i.castSucc <;> simp [mergePlane,h]

theorem exchange_other_fibre {r : ℕ} (i : Fin r) (j : Fin (r+1))
    (h₁ : j ≠ i.castSucc) (h₂ : j ≠ i.succ)
    (k : Fin (r+1)) (he : exchangeHeight i k = exchangeHeight i j) : k = j := by
  rw [exchangeHeight_eq_iff,mergePlane,mergePlane,if_neg h₁] at he
  split at he
  · exact (h₂ he.symm).elim
  exact he

end ClassicalFPP.SectionEight
