import AlgebraicFPP.Symplectic.QuaternionicPartitionLie
import AlgebraicFPP.Symplectic.QuaternionicLowerParameter
import AlgebraicFPP.Symplectic.AxesExtension

/-! Compatibility between the inclusion of a direct summand and the inclusion
defined by the fibres of the content. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)

namespace AxisPartition
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)

open PolarRestriction
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q) (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)

local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "U" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "D₀" => Contents.realization α β hα hβ i₀
local notation "D₁" => Contents.realization γ η hγ hη k₀
local notation "c" => quaternionicContentCoordinates α β
local notation "c₁" => quaternionicContentCoordinates γ η

theorem join_zero_blocks (x : G[r,t]) :
    blocks d.equiv ℂ (E[p,q] (d.join (x,0))).val =
      fromBlocks (E[r,t] x).val 0 0 (0 : M[u,v,ℂ]) := by
  rw [d.join_blocks,map_zero] <;> rfl

theorem join_first_mem (hc : (c₁) = (c) ∘ e) (x : (U).l) :
    d.join (x.val,0) ∈ (R).l := by
  have h : (c) ∘ d.equiv ∘ Sum.inl = (c₁) := by
    rw [hc]
    funext i
    exact congrArg (c) (d.first i)
  have h₀ : (R).grading.val = H[p,q] (c) := rfl
  have h₁ : (U).grading.val = H[r,t] (c₁) := rfl
  rw [mem_levi h₀,← (blocks d.equiv ℂ).injective.eq_iff,map_mul,map_mul,
    blocks_grade,h,d.join_zero_blocks,central_blocks]
  exact ⟨(mem_levi h₁ _).mp x.property,by rw [Matrix.mul_zero,Matrix.zero_mul]⟩

theorem join_first (a : Fibre.Selection (c) (c₁)) (he : a.axis = e)
    (hc : (c₁) = (c) ∘ e) (x : (U).l) :
    (a.inclusion (D₀) (D₁) x).val = d.join (x.val,0) := by
  let y : (R).l := ⟨d.join (x.val,0),d.join_first_mem α β hα hβ i₀ γ η hγ hη k₀ hc x⟩
  suffices h : a.inclusion (D₀) (D₁) x = y from congrArg Subtype.val h
  apply (D₀).inj
  change (D₀).matrix (a.extension (D₀) (D₁) x) = _
  rw [Fibre.Selection.extension_matrix,Contents.matrix_levi,Contents.matrix_levi]
  exact extend_of_blocks d.equiv a (fun i ↦ (d.first i).trans (congrFun he i).symm)
    (d.join_zero_blocks x.val)

end AxisPartition
end ClassicalFPP.SectionFive
