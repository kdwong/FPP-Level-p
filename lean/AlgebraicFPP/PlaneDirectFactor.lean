import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockDensity

/-! A Lie summand and its complementary ideal. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading

attribute [local instance 100] LieRing.ofAssociativeRing


variable {y g : Type} [LieRing y] [LieAlgebra ℂ y] [LieRing g] [LieAlgebra ℂ g]


structure DirectFactor (y g : Type) [LieRing y] [LieAlgebra ℂ y] [LieRing g] [LieAlgebra ℂ g] where
  fst : y →ₗ⁅ℂ⁆ g
  embed : g →ₗ⁅ℂ⁆ y
  project : ∀ X, fst (embed X) = X
  bracket : ∀ X Z, ⁅embed X,Z⁆ = embed ⁅X,fst Z⁆

namespace DirectFactor
variable (D : DirectFactor y g)

def snd : y →ₗ⁅ℂ⁆ D.fst.ker where
  toFun X := ⟨X - D.embed (D.fst X),by
    change D.fst (X - D.embed (D.fst X)) = 0
    rw [map_sub,D.project,sub_self]⟩
  map_add' X Y := Subtype.ext (by
    change X+Y - D.embed (D.fst (X+Y)) =
      X - D.embed (D.fst X) + (Y - D.embed (D.fst Y))
    rw [map_add,map_add];abel)
  map_smul' c X := Subtype.ext (by
    change c • X - D.embed (D.fst (c • X)) = c • (X - D.embed (D.fst X))
    rw [map_smul,map_smul,smul_sub])
  map_lie' {X Y} := Subtype.ext (by
    change ⁅X,Y⁆ - D.embed (D.fst ⁅X,Y⁆) =
      ⁅X-D.embed (D.fst X),Y-D.embed (D.fst Y)⁆
    rw [D.fst.map_lie,lie_sub,sub_lie,sub_lie,D.bracket,D.bracket,D.project,
      ←lie_skew X (D.embed (D.fst Y)),D.bracket,←lie_skew (D.fst Y) (D.fst X),map_neg,neg_neg,
      sub_self,sub_zero])

theorem snd_zero (X : g) : D.snd (D.embed X) = 0 :=
  Subtype.ext (show D.embed X - D.embed (D.fst (D.embed X)) = 0 by rw [D.project,sub_self])

theorem decompose (X : y) : D.embed (D.fst X) + (D.snd X).val = X := add_sub_cancel _ _

theorem split_bijective : Function.Bijective (D.fst.prod D.snd) := by
  constructor
  · intro X Y h
    have f : D.fst X = D.fst Y := congrArg Prod.fst h
    have s : D.snd X = D.snd Y := congrArg Prod.snd h
    exact (D.decompose X).symm.trans (by rw [f,s,D.decompose])
  rintro ⟨A,Z⟩
  have hz : D.fst Z.val = 0 := Z.property
  refine ⟨D.embed A + Z.val,Prod.ext ?_ ?_⟩
  · change D.fst _ = A
    rw [map_add,D.project,hz,add_zero]
  change D.snd _ = Z
  rw [map_add,D.snd_zero,zero_add]
  exact Subtype.ext (show Z.val - D.embed (D.fst Z.val) = Z.val by rw [hz,map_zero,sub_zero])

def split : y ≃ₗ⁅ℂ⁆ g × D.fst.ker := LieEquiv.ofBijective _ D.split_bijective

theorem on_summand (X : g) : D.split (D.embed X) = (X,0) :=
  Prod.ext (D.project _) (D.snd_zero _)

#print axioms on_summand
end DirectFactor
end ClassicalFPP.OrdinaryGrading
