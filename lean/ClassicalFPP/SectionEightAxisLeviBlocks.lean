import ClassicalFPP.SectionEightActiveAxes
import ClassicalFPP.SectionEightAxisBlocksZero
import ClassicalFPP.SectionEightSplitCentralizer

/-! A centralizing Lie vector with zero plane entries belongs to the compact Lie algebra. -/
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

private theorem upper_skew (X : 𝔤) (i j : Fin n) :
    (L X).toBlocks₁₂ i j = -(L X).toBlocks₁₂ j i := by
  have he := (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp
    (C.phi X).property (.inl i) (.inr j)
  exact neg_eq_iff_eq_neg.mp he.symm

private theorem lower_skew (X : 𝔤) (i j : Fin n) :
    (L X).toBlocks₂₁ i j = -(L X).toBlocks₂₁ j i := by
  have he := (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp
    (C.phi X).property (.inr i) (.inl j)
  exact neg_eq_iff_eq_neg.mp he.symm

private theorem axis_blocks (X : 𝔤) (h : ⁅H,X⁆ = 0) (i : Fin r) :
    (basic (a i) (b i)).val * (L X).toBlocks₂₁ =
      -((L X).toBlocks₁₂ * (basic (a i) (b i)).val) := by
  have he := congrArg C.defining (C.splitAxis_central hd h i)
  rw [LieHom.map_lie,map_zero,Ring.lie_def,sub_eq_zero,C.defining_axis] at he
  dsimp only at he
  rw [← Matrix.fromBlocks_toBlocks (L X),fromBlocks_multiply,fromBlocks_multiply] at he
  simpa only [toBlocks_fromBlocks₁₁,Matrix.zero_mul,Matrix.mul_zero,zero_add,
    add_zero,Matrix.mul_neg] using congrArg Matrix.toBlocks₁₁ he

theorem compact_of_zero_plane_entries (hδ : δ ≤ 1) (X : 𝔤) (h : ⁅H,X⁆ = 0)
    (hz : ∀ i, L X (.inl (a i)) (.inr (b i)) = 0) : X ∈ P.k := by
  obtain ⟨hu,hl⟩ := axes_blocks_zero hd hδ _ _ (C.upper_skew X) (C.lower_skew X)
    (C.axis_blocks hd X h) hz
  apply (cartan_compact_iff_complexTheta_fixed P X).mpr
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi (θ X)).val = (C.phi X).val
  rw [C.theta,matrixTheta_eq_self_iff]
  intro i j hne
  rcases i with i|i <;> rcases j with j|j
  · exact (hne rfl).elim
  · exact congrFun (congrFun hu i) j
  · exact congrFun (congrFun hl i) j
  exact (hne rfl).elim

end ClassicalFPP.SectionEight.StarCoordinates
