import ClassicalFPP.SectionEightExteriorBlockRange

/-! Every nonzero compact-stable subspace of a signed exterior block is the entire block. -/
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

theorem exteriorBlock_derivative (ε : ℝ) (A₀ : Mat) (B : Alt) :
    ∃ Y : P.k, ⁅Y.val,C.exteriorBlock ε B⁆ =
      C.exteriorBlock ε (exteriorDerivative A₀ B) := by
  have hz (A : Mat) : exteriorDerivative A 0 = 0 := by
    apply Subtype.ext
    simp [exteriorDerivative]
  by_cases h : ε = 1
  · obtain ⟨Y,hY⟩ := C.compact_matrix_exists A₀
    refine ⟨Y,?_⟩
    rw [C.exteriorBlock_apply,C.exteriorBlock_apply,if_pos h,if_pos h,
      C.offDiagonal_action Y A₀ hY,hz]
  obtain ⟨Y,hY⟩ := C.compact_matrix_exists (-A₀ᵀ)
  refine ⟨Y,?_⟩
  rw [C.exteriorBlock_apply,C.exteriorBlock_apply,if_neg h,if_neg h,
    C.offDiagonal_action Y (-A₀ᵀ) hY,hz,transpose_neg,transpose_transpose,neg_neg]

theorem exteriorDirection_eq_of_stable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
    (S : Submodule ℂ (𝔤)) (hp : ∀ X ∈ S, X ∈ P.p)
    (hc : ∀ Y : P.k, ∀ X ∈ S, ⁅Y.val,X⁆ ∈ S)
    (he : ∀ X ∈ S, ⁅H₀,X⁆ = ((ε:ℂ)*2) • X) (hn : ∃ X ∈ S, X ≠ 0) :
    LinearMap.range (C.exteriorDirection hd ε) = S := by
  rw [C.exteriorDirection_range]
  have hle : S ≤ LinearMap.range (C.exteriorBlock ε) :=
    fun X hx ↦ C.mem_exteriorBlock ε hs X (hp X hx) (he X hx)
  obtain ⟨X,hx,hX⟩ := hn
  obtain ⟨B,rfl⟩ := hle hx
  have hB : B ≠ 0 := fun h ↦ hX (by rw [h,map_zero])
  have ht : S.comap (C.exteriorBlock ε) = ⊤ := by
    refine alternating_simple _ ?_ B hx hB
    intro A₀ F hf
    obtain ⟨Y,hY⟩ := C.exteriorBlock_derivative ε A₀ F
    change C.exteriorBlock ε (exteriorDerivative A₀ F) ∈ S
    rw [← hY]
    exact hc Y _ hf
  refine le_antisymm ?_ hle
  rintro _ ⟨F,rfl⟩
  exact show F ∈ S.comap (C.exteriorBlock ε) by rw [ht]; trivial

end ClassicalFPP.SectionEight.StarCoordinates
