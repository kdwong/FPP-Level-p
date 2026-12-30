import AlgebraicFPP.Symplectic.AlgebraicTensorFactors
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.PairCategory

/-! The exterior product decomposition as an isomorphism of algebraic modules. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

open Representations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
  (X : Representations.{u} (productPairCoordinates P Q))

local notation "G" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "H" => WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)
local notation "ε₁" => MonoidHom.id (G)
local notation "ε₂" => MonoidHom.id (H)
local notation "ε" => productPointHom A B (ε₁) (ε₂)

/-- The exterior decomposition intertwines the rational coaction and
the Lie action in the algebraic Harish–Chandra category. -/
theorem decomposition (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{u} P) (W : Representations.{u} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      ∃ f : X.V ≃ₗ[ℂ] (U.V ⊗[ℂ] W.V),
        X.Intertwines (productPairTensor P Q hC U W) f.toLinearMap := by
  obtain ⟨U,W,hU,iU,hW,iW,E,hk,hl⟩ := factors P Q X hX hadm
  let T := productPairTensor P Q hC U W
  have hf : T.Intertwines X E.toLinearMap := by
    constructor
    · rintro ⟨x,y⟩ v
      change E (T.action (x,y) v) = X.action (x,y) (E v)
      induction v using TensorProduct.induction_on with
      | zero => rw [map_zero,map_zero,map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
      | tmul a b => exact hl x y a b
    · symm
      apply colinear_of_algebraicPoints hC (c := T.coaction) (d := X.coaction) E.toLinearMap
      intro p v
      let k := productPointEquiv A B (toConv p)
      have e : p = ((ε) (k.1,k.2)).ofConv :=
        congrArg WithConv.ofConv ((productPointEquiv A B).symm_apply_apply (toConv p)).symm
      rw [e]
      change E (atPoint ((ε) (k.1,k.2)).ofConv (productPairTensor P Q hC U W).coaction v) =
        atPoint ((ε) (k.1,k.2)).ofConv X.coaction (E v)
      induction v using TensorProduct.induction_on with
      | zero => rw [map_zero,map_zero,map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
      | tmul a b =>
        rw [productPairTensor_atPoint,productPointHom_comp_inl,productPointHom_comp_inr]
        exact hk k.1 k.2 a b
  refine ⟨U,W,hU,iU,hW,iW,E.symm,intertwines_of_injective_comp hf E.injective ?_⟩
  have hid : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ E.apply_symm_apply x
  rw [hid]
  exact intertwines_id X

end ClassicalFPP.SectionFour.AlgebraicProduct
