import AlgebraicFPP.OrthogonalBlockDecomposition

/-! Joining the supported Lie algebras inside the original Levi. -/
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
  (T : LieSubalgebra ℂ g) (hT : ∀ X, X ∈ T ↔ ⁅X,H⁆ = 0)
  {k : Type} [LieRing k] [LieAlgebra ℂ k] (e : k ≃ₗ⁅ℂ⁆ block φ s H)

local notation "W" => block φ sᶜ H

/-- Addition in the original Lie algebra, with a prescribed realization
of the first summand. -/
def join : (k × (W)) →ₗ⁅ℂ⁆ T where
  toFun x := ⟨(e x.1).val + x.2.val,(hT _).mpr (by
    rw [add_lie,(e x.1).property.2,x.2.property.2,zero_add])⟩
  map_add' x y := by
    apply Subtype.ext
    change (e (x.1+y.1)).val + (x.2.val+y.2.val) =
      (e x.1).val + x.2.val + ((e y.1).val+y.2.val)
    rw [map_add]
    exact add_add_add_comm ..
  map_smul' c x := by
    apply Subtype.ext
    change (e (c • x.1)).val + c • x.2.val = c • ((e x.1).val + x.2.val)
    rw [map_smul,smul_add]
    <;> rfl
  map_lie' {x y} := by
    apply Subtype.ext
    change (e ⁅x.1,y.1⁆).val + ⁅x.2.val,y.2.val⁆ =
      ⁅(e x.1).val + x.2.val,(e y.1).val + y.2.val⁆
    have hc (a : k) (b : W) : ⁅(e a).val,b.val⁆ = 0 :=
      block_commute φ s H disjoint_compl_right (e a).property b.property
    have hc' : ⁅x.2.val,(e y.1).val⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
    rw [e.map_lie,add_lie,lie_add,lie_add,hc,hc',zero_add,add_zero]
    <;> rfl

theorem join_apply (x : k) (y : W) :
    (join φ s H T hT e (x,y)).val = (e x).val + y.val := rfl

theorem join_bijective (ho : Function.Involutive o)
    (hs : ∀ i, o i ∈ s ↔ i ∈ s) (d : J → ℂ)
    (hd : (φ H).val = Matrix.diagonal d)
    (he : ∀ i j, d i = d j → (i ∈ s ↔ j ∈ s)) :
    Function.Bijective (join φ s H T hT e) := by
  constructor
  · rintro ⟨x,y⟩ ⟨z,t⟩ h
    have h₀ := congrArg Subtype.val h
    rw [join_apply,join_apply] at h₀
    have hu := block_unique φ s H (e x).property y.property (e z).property t.property h₀
    exact Prod.ext (e.injective (Subtype.ext hu.1)) (Subtype.ext hu.2)
  intro X
  obtain ⟨Y,hY,Z,hZ,h⟩ := block_decomposition φ s H ho hs d hd he X.val
    ((hT _).mp X.property)
  refine ⟨(e.symm ⟨Y,hY⟩,⟨Z,hZ⟩),Subtype.ext ?_⟩
  rw [join_apply,e.apply_symm_apply]
  exact h

end ClassicalFPP.CompactFactor
