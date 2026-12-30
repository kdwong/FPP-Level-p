import ClassicalFPP.PairedMatrixSupport

/-! The orthogonal summands of a grading centralizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (s : Set J) (H : g)

/-- The summand of the centralizer of the grading element supported on
the indicated subspace of the defining representation. -/
def block : LieSubalgebra ℂ g where
  carrier := {X | Supported s (φ X).val ∧ ⁅X,H⁆ = 0}
  zero_mem' := by
    change Supported s (φ 0).val ∧ ⁅(0:g),H⁆ = 0
    rw [map_zero,zero_lie]
    exact ⟨Supported.zero s,rfl⟩
  add_mem' {X Y} hx hy := by
    change Supported s (φ (X + Y)).val ∧ ⁅X + Y,H⁆ = 0
    rw [map_add,add_lie,hx.2,hy.2,add_zero]
    exact ⟨hx.1.add hy.1,rfl⟩
  smul_mem' c X hx := by
    change Supported s (φ (c • X)).val ∧ ⁅c • X,H⁆ = 0
    rw [map_smul,smul_lie,hx.2,smul_zero]
    exact ⟨hx.1.smul c,rfl⟩
  lie_mem' {X Y} hx hy := by
    change Supported s (φ ⁅X,Y⁆).val ∧ ⁅⁅X,Y⁆,H⁆ = 0
    rw [φ.map_lie]
    refine ⟨hx.1.lie hy.1,?_⟩
    have he := leibniz_lie X Y H
    rw [hx.2,hy.2,lie_zero,lie_zero,add_zero] at he
    exact he.symm

theorem block_commute {t : Set J} (hd : Disjoint s t)
    {X Y : g} (hx : X ∈ block φ s H) (hy : Y ∈ block φ t H) : ⁅X,Y⁆ = 0 := by
  apply φ.injective
  change φ ⁅X,Y⁆ = φ 0
  rw [φ.map_lie,map_zero]
  exact Subtype.ext (hx.1.lie_zero hy.1 hd)

variable (P : GKCoordinates (ℂ ⊗[ℝ] A) g)

/-- The compact directions of a summand of the grading centralizer. -/
abbrev directions : LieSubalgebra ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
  (block φ s H).comap P.inclusion

theorem mem_directions (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    D ∈ directions φ s H P ↔ Supported s (φ (P.inclusion D)).val ∧ ⁅P.inclusion D,H⁆ = 0 :=
  Iff.rfl

end ClassicalFPP.CompactFactor
