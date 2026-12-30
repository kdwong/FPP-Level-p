import ClassicalFPP.SectionEightAxisLeviBlocks
import ClassicalFPP.SectionEightSplitParabolic

/-! The split axes and the compact centralizer span the Levi Lie algebra. -/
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
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "A₀" i:arg => C.splitAxis hd i
local notation "L" => C.defining
local notation "H" => C.splitElement hd

/-- The upper-right coordinate of the plane in the alternating block. -/
def axisCoordinate (i : Fin r) : Module.Dual ℂ (𝔤) where
  toFun X := L X (.inl (a i)) (.inr (b i))
  map_add' X Y := by rw [map_add,Matrix.add_apply]
  map_smul' c X := by rw [map_smul,Matrix.smul_apply]; rfl

theorem axisCoordinate_axis (i j : Fin r) :
    C.axisCoordinate hd i (A₀ j) = if j = i then 1 else 0 := by
  change L (A₀ j) (.inl (a i)) (.inr (b i)) = _
  rw [C.defining_axis]
  change (basic (a j) (b j)).val (a i) (b i) = _
  have h₁ : a j = a i ↔ j = i := by simp only [planeFirst,Fin.ext_iff]; omega
  have h₂ : b j = b i ↔ j = i := by simp only [planeSecond,Fin.ext_iff]; omega
  have h₃ : b j ≠ a i := by simp only [planeFirst,planeSecond,Ne,Fin.ext_iff]; omega
  simp [basic,Matrix.single_apply,h₁,h₂,h₃]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
local notation "q" => C.splitParabolic hd

/-- A split axis as an element of the nonnegative Lie algebra. -/
def parabolicAxis (i : Fin r) : q := ⟨A₀ i,C.splitAxis_mem hd i⟩

theorem axis_sum (c : Fin r → ℂ) :
    ((∑ j, c j • C.parabolicAxis hd j : q) : 𝔤) = ∑ j, c j • A₀ j := by
  change (q).incl (∑ j, c j • C.parabolicAxis hd j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul (q).incl _ _

theorem centralizer_decomposition (hδ : δ ≤ 1) (Y : q) (hy : ⁅H,Y.val⁆ = 0) :
    ∃ (Z : q) (c : Fin r → ℂ), Z.val ∈ P.k ∧ Y = Z + ∑ j, c j • C.parabolicAxis hd j := by
  let c := fun i ↦ C.axisCoordinate hd i Y.val
  let W := ∑ j, c j • C.parabolicAxis hd j
  refine ⟨Y-W,c,?_,(sub_add_cancel _ _).symm⟩
  have hw : W.val = ∑ j, c j • A₀ j := C.axis_sum hd c
  change Y.val - W.val ∈ P.k
  apply C.compact_of_zero_plane_entries hd hδ
  · let h₀ := LieAlgebra.ad ℂ (𝔤) (H)
    have hW : ⁅H,W.val⁆ = 0 := by
      change h₀ W.val = 0
      rw [hw,map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul]
      have h : h₀ (A₀ i) = 0 := by
        change ⁅H,A₀ i⁆ = 0
        rw [← lie_skew,C.splitAxis_central hd (lie_self _) i,neg_zero]
      rw [h,smul_zero]
    exact (map_sub h₀ _ _).trans (by change ⁅H,Y.val⁆ - ⁅H,W.val⁆ = 0; rw [hy,hW,sub_zero])
  intro i
  change C.axisCoordinate hd i (Y.val - W.val) = 0
  rw [hw,map_sub,map_sum]
  simp [axisCoordinate_axis,c]

end ClassicalFPP.SectionEight.StarCoordinates
