import ClassicalFPP.SectionEightExteriorCompactBlocks
import ClassicalFPP.SectionEightExterior

/-! The noncompact summand as the direct sum of the two alternating blocks. -/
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

theorem offDiagonal_surjective [IsKilling ℂ (ℂ ⊗[ℝ] g)] (X : 𝔤) (hx : X ∈ P.p) :
    ∃ B F : Alt, C.offDiagonal (B,F) = X := by
  let M := (C.phi X).val
  have hm := (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp (C.phi X).property
  have hb : M.toBlocks₁₂ ∈ alternating (Fin n) := by
    change M.toBlocks₁₂ᵀ = -M.toBlocks₁₂
    ext i j
    exact hm (.inl i) (.inr j)
  have hf : M.toBlocks₂₁ ∈ alternating (Fin n) := by
    change M.toBlocks₂₁ᵀ = -M.toBlocks₂₁
    ext i j
    exact hm (.inr i) (.inl j)
  have hz := (C.noncompact X).mp hx
  refine ⟨⟨_,hb⟩,-(⟨_,hf⟩ : Alt),C.phi.injective (Subtype.ext ?_)⟩
  change (C.phi (C.offDiagonal ((⟨_,hb⟩ : Alt),-(⟨_,hf⟩ : Alt)))).val = M
  rw [C.offDiagonal_matrix,Submodule.coe_neg,neg_neg]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact (hz (.inl i) (.inl j) rfl).symm
  · rfl
  · rfl
  exact (hz (.inr i) (.inr j) rfl).symm

end ClassicalFPP.SectionEight.StarCoordinates
