import ClassicalFPP.SectionEightExteriorBlocks
import ClassicalFPP.SectionEightPlaneCommuting

/-! Noncompact directions in the positive and negative exterior squares. -/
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
local notation "I" => Index r δ

/-- In coordinates numbered by the planes, the two signs give the upper
and lower alternating blocks, respectively. -/
def exteriorDirection (hd : n = 2*r + δ) (ε : ℝ) : alternating I →ₗ[ℂ] (𝔤) :=
  let e := (relabel (numbering hd)).toLinearMap
  C.offDiagonal.comp (if ε = 1 then e.prod 0 else (0 : alternating I →ₗ[ℂ] alternating (Fin n)).prod e)

theorem exteriorDirection_pos (B : alternating I) :
    C.exteriorDirection hd 1 B = C.offDiagonal (relabel (numbering hd) B,0) := by
  simp [exteriorDirection]

theorem exteriorDirection_neg (B : alternating I) :
    C.exteriorDirection hd (-1) B = C.offDiagonal (0,relabel (numbering hd) B) := by
  norm_num [exteriorDirection]

theorem exteriorDirection_injective (ε : ℝ) : Function.Injective (C.exteriorDirection hd ε) := by
  intro B F h
  unfold exteriorDirection at h
  by_cases hε : ε = 1
  · simp only [if_pos hε,LinearMap.comp_apply] at h
    exact (relabel (numbering hd)).injective (congrArg Prod.fst (C.offDiagonal_injective h))
  simp only [if_neg hε,LinearMap.comp_apply] at h
  exact (relabel (numbering hd)).injective (congrArg Prod.snd (C.offDiagonal_injective h))

theorem exteriorDirection_plane (ε : ℝ) (i : Fin r) :
    C.exteriorDirection hd ε (basic (axis i 0) (axis i 1)) =
      if ε = 1 then C.splitPositive hd i else C.splitNegative hd i := by
  by_cases h : ε = 1
  · subst ε
    rw [C.exteriorDirection_pos,relabel_basic,numbering_first,numbering_second,
      C.offDiagonal_positive,if_pos rfl]
    rfl
  rw [if_neg h]
  have he : C.exteriorDirection hd ε = C.exteriorDirection hd (-1) := by
    norm_num [exteriorDirection,h]
  rw [he,C.exteriorDirection_neg,relabel_basic,numbering_first,numbering_second,
    C.offDiagonal_negative]
  rfl

theorem exteriorDirection_sum (y : Fin r → ℂ) :
    C.exteriorDirection hd 1 (areaEmbedding δ y) +
      C.exteriorDirection hd (-1) (areaEmbedding δ y) = ∑ i, y i • C.splitAxis hd i := by
  have he : y = ∑ i, y i • (Pi.single i 1 : Fin r → ℂ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,areaEmbedding_single,exteriorDirection_plane,
    if_true,if_neg (by norm_num : (-1:ℝ) ≠ 1),splitAxis,smul_add,Finset.sum_add_distrib]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem offDiagonal_mem (B F : alternating (Fin n)) : C.offDiagonal (B,F) ∈ P.p := by
  rw [C.noncompact,C.offDiagonal_matrix]
  rintro (i|i) (j|j) h <;> simp [side] at h ⊢

theorem exteriorDirection_mem (ε : ℝ) (B : alternating I) :
    C.exteriorDirection hd ε B ∈ P.p := by
  change C.offDiagonal _ ∈ P.p
  exact C.offDiagonal_mem _ _

end ClassicalFPP.SectionEight.StarCoordinates
