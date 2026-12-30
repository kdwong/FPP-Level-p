import ClassicalFPP.SectionEightExteriorBlockAction
import ClassicalFPP.SectionEightExteriorDecomposition

/-! The two exterior squares are the noncompact eigenspaces of the central compact element. -/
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

/-- The upper alternating block for the positive sign and minus the
lower alternating block for the negative sign. -/
def exteriorBlock (ε : ℝ) : Alt →ₗ[ℂ] (𝔤) :=
  C.offDiagonal.comp (if ε = 1 then LinearMap.inl ℂ (Alt) (Alt) else LinearMap.inr ℂ (Alt) (Alt))

theorem exteriorBlock_apply (ε : ℝ) (B : Alt) :
    C.exteriorBlock ε B = if ε = 1 then C.offDiagonal (B,0) else C.offDiagonal (0,B) := by
  by_cases h : ε = 1 <;> simp [exteriorBlock,h]

theorem exteriorDirection_range (ε : ℝ) :
    LinearMap.range (C.exteriorDirection hd ε) = LinearMap.range (C.exteriorBlock ε) := by
  let e := relabel (numbering hd)
  have h : C.exteriorDirection hd ε = (C.exteriorBlock ε).comp e.toLinearMap := by
    ext B : 1
    rw [LinearMap.comp_apply,C.exteriorBlock_apply]
    by_cases he : ε = 1 <;> simp [exteriorDirection,e,he]
  rw [h,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]

theorem mem_exteriorBlock [IsKilling ℂ (ℂ ⊗[ℝ] g)] (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
    (X : 𝔤) (hx : X ∈ P.p) (hX : ⁅H₀,X⁆ = ((ε:ℂ)*2) • X) :
    X ∈ LinearMap.range (C.exteriorBlock ε) := by
  obtain ⟨B,F,rfl⟩ := C.offDiagonal_surjective X hx
  rw [C.scalar_offDiagonal,← map_smul] at hX
  have he := C.offDiagonal_injective hX
  rcases hs with rfl|rfl
  · have hf : (-2:ℂ) • F = (2:ℂ) • F := by
      simpa using congrArg Prod.snd he
    have hz : F = 0 := by
      by_contra hn
      have h : (-2:ℂ) = 2 := smul_left_injective ℂ hn hf
      norm_num at h
    exact ⟨B,by rw [C.exteriorBlock_apply,if_pos rfl,hz]⟩
  have hb : (2:ℂ) • B = (-2:ℂ) • B := by
    simpa using congrArg Prod.fst he
  have hz : B = 0 := by
    by_contra hn
    have h : (2:ℂ) = -2 := smul_left_injective ℂ hn hb
    norm_num at h
  exact ⟨F,by rw [C.exteriorBlock_apply,if_neg (by norm_num : (-1:ℝ) ≠ 1),hz]⟩

end ClassicalFPP.SectionEight.StarCoordinates
