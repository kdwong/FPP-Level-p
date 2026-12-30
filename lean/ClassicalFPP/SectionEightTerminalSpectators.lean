import ClassicalFPP.SectionEightTerminalRow
import ClassicalFPP.ComplexRankOneCoordinates
import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.SectionEightWallHeights

/-! Commutation of all the preceding planes with the terminal rows. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)


variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "I₀" => Fin 2 × Fin δ
local notation "E₁" i:arg => C.positivePlane (firstIndex hd i) (extraIndex hd i)
local notation "F₁" i:arg => C.negativePlane (firstIndex hd i) (extraIndex hd i)
local notation "R₀" => C.terminalRow hd
local notation "H₀" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "A₀" j:arg => C.splitAxis hd j

theorem terminal_disjoint (j : Fin (r+1)) (hj : j ≠ j₀)
    (u v : Fin n) (hu : 2*r ≤ u.val) (hv : 2*r ≤ v.val) :
    ⁅H₀ j,C.positivePlane u v⁆ = 0 ∧ ⁅H₀ j,C.negativePlane u v⁆ = 0 ∧
    ⁅A₀ j,C.positivePlane u v⁆ = 0 ∧ ⁅A₀ j,C.negativePlane u v⁆ = 0 := by
  have hj' : j.val ≠ r := fun h ↦ hj (Fin.ext h)
  have h := C.plane_weights u v (C.splitCoroot hd j)
  rw [C.splitCoroot_coords,C.splitCoroot_coords,if_neg (show u.val/2 ≠ j.val by omega),
    if_neg (show v.val/2 ≠ j.val by omega),add_zero,neg_zero,zero_smul,zero_smul] at h
  have he : ⁅C.splitPositive hd j,C.positivePlane u v⁆ = 0 :=
    C.positive_same_sign _ _ _ _
  have hf : ⁅C.splitNegative hd j,C.negativePlane u v⁆ = 0 :=
    C.negative_same_sign _ _ _ _
  have hp := ComplexRankOne.once_zero (C.split_triple hd j) h.1 he
  have hn := ComplexRankOne.once_zero (C.split_triple hd j).symm
    (show ⁅-(H₀ j),C.negativePlane u v⁆ = 0 by rw [neg_lie,h.2,neg_zero]) hf
  exact ⟨h.1,h.2,by rw [splitAxis,add_lie,he,hp,add_zero],
    by rw [splitAxis,add_lie,hn,hf,add_zero]⟩

theorem spectator_commutes (j : Fin (r+1)) (hj : j ≠ j₀) :
    (R₀).Commutes (H₀ j) ∧ (R₀).Commutes (A₀ j) := by
  have ht := C.terminal_disjoint hd j hj a b (by simp [planeFirst]) (by simp [planeSecond])
  have hi (i : I₀) := C.terminal_disjoint hd j hj (firstIndex hd i) (extraIndex hd i)
    (by simp [firstIndex]) (by simp only [extraIndex]; omega)
  exact ⟨⟨ht.1,ht.2.1,fun i ↦ (hi i).1,fun i ↦ (hi i).2.1⟩,
    ⟨ht.2.2.1,ht.2.2.2,fun i ↦ (hi i).2.2.1,fun i ↦ (hi i).2.2.2⟩⟩

theorem terminal_sum_action {X : 𝔤}
    (h : ∀ j : Fin (r+1), j ≠ j₀ → ⁅A₀ j,X⁆ = 0)
    (u : Fin (r+1) → ℂ) : ⁅∑ j, u j • A₀ j,X⁆ = u j₀ • ⁅W,X⁆ := by
  have hsm (j : Fin (r+1)) : ⁅u j • A₀ j,X⁆ = u j • ⁅A₀ j,X⁆ := smul_lie (u j) (C.splitAxis hd j) X
  rw [sum_lie,Finset.sum_eq_single j₀]
  · exact hsm _
  · intro j _ hj
    rw [hsm,h j hj,smul_zero]
  simp

theorem terminal_commutes : (R₀).Commutes (C.splitElement hd - (R₀).axis) ∧
    (R₀).Commutes (C.blockElement hd terminalHeight) := by
  have ht (X : 𝔤) (h : ∀ j : Fin (r+1), j ≠ j₀ → ⁅A₀ j,X⁆ = 0) :
      ⁅C.splitElement hd - (R₀).axis,X⁆ = 0 ∧
      ⁅C.blockElement hd terminalHeight,X⁆ = 0 := by
    rw [sub_lie,C.terminal_axis,splitElement,blockElement,C.terminal_sum_action hd h,
      C.terminal_sum_action hd h,(terminalHeight_zero j₀).mpr rfl]
    simp
  have he := ht (R₀).e fun j hj ↦ (C.spectator_commutes hd j hj).2.e
  have hf := ht (R₀).f fun j hj ↦ (C.spectator_commutes hd j hj).2.f
  have hp (i : I₀) := ht ((R₀).ep i) fun j hj ↦ (C.spectator_commutes hd j hj).2.ep i
  have hn (i : I₀) := ht ((R₀).fp i) fun j hj ↦ (C.spectator_commutes hd j hj).2.fp i
  exact ⟨⟨he.1,hf.1,fun i ↦ (hp i).1,fun i ↦ (hn i).1⟩,
    ⟨he.2,hf.2,fun i ↦ (hp i).2,fun i ↦ (hn i).2⟩⟩

end ClassicalFPP.SectionEight.StarCoordinates
