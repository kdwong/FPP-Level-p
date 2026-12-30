import ClassicalFPP.SectionEightAxisBracket

/-! Restriction of an infinitesimally compact-invariant bilinear form to the split axes. -/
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

variable (B : (ℂ ⊗[ℝ] g) →ₗ[ℂ] (ℂ ⊗[ℝ] g) →ₗ[ℂ] ℂ)
  (hB : ∀ (T : P.k) X Y, B ⁅T.val,X⁆ Y = -B X ⁅T.val,Y⁆)
local notation "A₀" i:arg => C.splitAxis hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "T₀" i:arg => ((C.splitCoroot hd i : P.k) : 𝔤)

theorem coroot_annihilates_axis (i j : Fin r) (h : i ≠ j) :
    ⁅T₀ i,A₀ j⁆ = 0 := by
  obtain ⟨he,hf⟩ := C.splitCoroot_commute hd j i h.symm
  rw [← lie_skew,splitAxis,add_lie,he,hf,add_zero,neg_zero]

include hB in
theorem axes_orthogonal (i j : Fin r) (h : i ≠ j) :
    B (A₀ i) (A₀ j) = 0 := by
  have he := hB (C.splitCoroot hd i).val (E₀ i) (A₀ j)
  have hf := hB (C.splitCoroot hd i).val (F₀ i) (A₀ j)
  rw [C.coroot_annihilates_axis hd i j h,(C.split_triple hd i).lie_h_e_nsmul,
    two_smul,map_add,LinearMap.add_apply,map_zero,neg_zero] at he
  rw [C.coroot_annihilates_axis hd i j h,(C.split_triple hd i).lie_h_f_nsmul,
    two_smul,map_neg,map_add,LinearMap.neg_apply,LinearMap.add_apply,map_zero,neg_zero] at hf
  change B (E₀ i + F₀ i) (A₀ j) = 0
  rw [map_add,LinearMap.add_apply]
  linear_combination he / 2 - hf / 2

include hB in
theorem axes_equal (i j : Fin r) : B (A₀ i) (A₀ i) = B (A₀ j) (A₀ j) := by
  by_cases h : i = j
  · rw [h]
  obtain ⟨Y,hs,hdiff⟩ := C.axis_rotation hd i j h
  have he := hB Y ⁅Y.val,A₀ i - A₀ j⁆ (A₀ i + A₀ j)
  rw [hs,hdiff] at he
  simp only [map_add,map_sub,map_neg,map_zero,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.neg_apply,C.axes_orthogonal hd B hB i j h,
    C.axes_orthogonal hd B hB j i (Ne.symm h),neg_zero] at he
  linear_combination -he / 4

include hB in
theorem axes_diagonal (o i j : Fin r) :
    B (A₀ i) (A₀ j) = if i = j then B (A₀ o) (A₀ o) else 0 := by
  split
  · subst j
    exact C.axes_equal hd B hB _ _
  exact C.axes_orthogonal hd B hB _ _ ‹_›

end ClassicalFPP.SectionEight.StarCoordinates
