import ClassicalFPP.SphericalActiveBlockAdjoint
import ClassicalFPP.SphericalActiveScalarSection

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- Taking a single diagonal block is multiplicative on upper
triangular block matrices. -/
theorem triangular_entry_product {X Y : Full} (hX : X ∈ triangular n T)
    (hY : Y ∈ triangular n T) (i : I) :
    entry (X * Y) i i = entry X i i * entry Y i i := by
  rw [entry_product]
  refine Finset.sum_eq_single i ?_ (by simp)
  intro j _ h
  rcases h.lt_or_gt with hji | hij
  · have he : entry X i j = 0 := by
      ext t u
      exact hX (i,t) (j,u) (not_le.mpr hji)
    rw [he,zero_mul]
  · have he : entry Y j i = 0 := by
      ext t u
      exact hY (j,t) (i,u) (not_le.mpr hij)
    rw [he,mul_zero]

theorem diagonal_entry (X : Full) (i : I) :
    diagonal X i = Matrix.trace (entry X i i) / Fintype.card T := rfl

theorem diagonal_bracket {X Y : Full} (hX : X ∈ triangular n T) (hY : Y ∈ triangular n T) :
    diagonal ⁅X,Y⁆ = 0 := by
  rw [Ring.lie_def,map_sub,sub_eq_zero]
  funext i
  rw [diagonal_entry,diagonal_entry,triangular_entry_product hX hY,
    triangular_entry_product hY hX,Matrix.trace_mul_comm]

theorem scalarBlocks_upper (a : I → ℂ) :
    scalarBlocks T a ∈ triangular n T := by
  intro i j h
  have hn : i ≠ j := by
    intro he
    subst j
    exact h le_rfl
  simp [scalarBlocks,Matrix.diagonal_apply,hn]

end ClassicalFPP.SectionNine.ActiveBlock
