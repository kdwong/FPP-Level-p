import ClassicalFPP.SectionEightPlaneSymbols
import ClassicalFPP.SectionEightExteriorDecomposition
import ClassicalFPP.SectionEightExteriorBlockAction

/-! Nondegeneracy and orthogonality of the defining trace form. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => alternating (Fin n)
local notation "H₀" => ((C.scalarElement : P.k) : 𝔤)

local notation "B₀" => tracePair C.defining

theorem defining_trace_nondegenerate : LinearMap.Nondegenerate (B₀) := by
  have h : ∀ Y : 𝔤, (∀ Z : 𝔤, (B₀) Y Z = 0) → Y = 0 := by
    intro Y hY
    have hh := C.planeFamilies.recover Y
    simp only [hY,zero_smul,Finset.sum_const_zero] at hh
    exact hh.symm
  refine ⟨h,fun Y hY ↦ h Y ?_⟩
  intro Z
  rw [tracePair_symm,hY]

theorem defining_trace_bracket (X Y Z : 𝔤) :
    (B₀) ⁅X,Y⁆ Z = -(B₀) Y ⁅X,Z⁆ := by
  rw [tracePair_bracket,tracePair_symm C.defining ⁅X,Z⁆]

theorem defining_trace_orthogonal [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    (Y : 𝔤) (hY : Y ∈ P.p) (Z : P.k) : (B₀) Y Z.val = 0 := by
  obtain ⟨B,F,rfl⟩ := C.offDiagonal_surjective Y hY
  have h := C.defining_trace_bracket (H₀)
    (C.offDiagonal (((2:ℂ)⁻¹) • B,((-2:ℂ)⁻¹) • F)) Z.val
  rw [C.scalar_offDiagonal,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),
    smul_inv_smul₀ (by norm_num : (-2:ℂ) ≠ 0),C.scalarElement_central,map_zero,neg_zero] at h
  exact h

end ClassicalFPP.SectionEight.StarCoordinates
