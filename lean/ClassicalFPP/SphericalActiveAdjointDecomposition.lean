import ClassicalFPP.SphericalActiveBlockAdjoint

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)
variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

/-- The self-adjoint summand in the given general linear coordinates. -/
def symmetricSpace : Submodule ℂ l where
  carrier := {X | blockAdjoint ρ (L X) = L X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change blockAdjoint ρ (L X) = L X at hX
    change blockAdjoint ρ (L Y) = L Y at hY
    change blockAdjoint ρ (L (X + Y)) = L (X + Y)
    rw [map_add,map_add,hX,hY]
  smul_mem' := by
    intro a X hX
    change blockAdjoint ρ (L X) = L X at hX
    change blockAdjoint ρ (L (a • X)) = L (a • X)
    rw [map_smul,map_smul,hX]

theorem symmetricSpace_iff (X : l) :
    X ∈ symmetricSpace L ρ ↔ blockAdjoint ρ (L X) = L X := Iff.rfl

theorem compact_adjoint_neg (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z)) (A : k) :
    blockAdjoint ρ (L (j A)) = -L (j A) :=
  (adjoint_neg_iff _ _).mpr ((hK _).mp ⟨A,rfl⟩)

theorem symmetricSpace_stable (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    (hm : ∀ a b, ρ (a*b) = ρ b * ρ a) (A : k) (X : l)
    (hX : X ∈ symmetricSpace L ρ) : ⁅j A,X⁆ ∈ symmetricSpace L ρ := by
  rw [symmetricSpace_iff] at hX ⊢
  rw [L.map_lie,Ring.lie_def,map_sub,adjoint_product ρ hm,adjoint_product ρ hm,hX,
    compact_adjoint_neg L j ρ hK,mul_neg,neg_mul,neg_sub_neg]

/-- The two eigenspaces of the adjoint involution form the Cartan decomposition. -/
theorem symmetricSpace_isCompl (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    (hi : Function.Involutive ρ) :
    IsCompl (symmetricSpace L ρ) j.range.toSubmodule := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro X hX h
    have h₀ := (symmetricSpace_iff L ρ X).mp hX
    have h₁ := (adjoint_neg_iff ρ (L X)).mpr ((hK X).mp h)
    have he : (2 : ℂ) • L X = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (h₀.symm.trans h₁)
    exact L.injective ((smul_eq_zero.mp he).resolve_left two_ne_zero |>.trans (map_zero L).symm)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro X _
    let Y := L.symm (blockAdjoint ρ (L X))
    have hY : L Y = blockAdjoint ρ (L X) := L.apply_symm_apply _
    refine Submodule.mem_sup.mpr ⟨(1/2 : ℂ) • (X + Y),?_,(1/2 : ℂ) • (X - Y),?_,?_⟩
    · rw [symmetricSpace_iff,map_smul,map_add,hY,map_smul,map_add,adjoint_involutive ρ hi,
        add_comm (blockAdjoint ρ (L X))]
    · change (1/2 : ℂ) • (X - Y) ∈ j.range
      rw [hK,← adjoint_neg_iff,map_smul,map_sub,hY,map_smul,map_sub,
        adjoint_involutive ρ hi,← neg_sub (L X),smul_neg]
    · module

end ClassicalFPP.SectionNine.CompactInduction
