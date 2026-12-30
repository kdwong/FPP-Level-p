import AlgebraicFPP.Symplectic.AlgebraicTensorFactors
import ClassicalFPP.ProductColinearMap

/-! Algebraic tensor factors with an intertwiner of the rational coactions. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFour.AlgebraicProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [S : Q.Presentation]
  (X : Representations.{0} (productPairCoordinates P Q))
local notation "C₀" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)

theorem rational_factors_of_maps
    {G H : Type} [Group G] [Group H]
    (a : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (b : H →* WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))
    (ha : SeparatingPointFamily fun k ↦ (a k).ofConv)
    (hb : SeparatingPointFamily fun l ↦ (b l).ofConv)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{0} P) (W : Representations.{0} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      letI := productRationalTensor U.coaction W.coaction
      letI := X.coaction
      ∃ F : Hom ℂ (C₀) (U.V ⊗[ℂ] W.V) X.V, Function.Bijective F ∧
        ∀ x y v w, F (U.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
          X.action (x,y) (F (v ⊗ₜ[ℂ] w)) := by
  obtain ⟨U,W,hU,iU,hW,iW,E,hK,hL⟩ :=
    factors_of_product_maps P Q (productPairCoordinates_leftRestriction P Q)
      (productPairCoordinates_rightRestriction P Q) X a b ha hb rfl rfl hX hadm
  have hc := product_colinear_of_point_tensor a b ha hb U.coaction W.coaction X.coaction E hK
  letI := productRationalTensor U.coaction W.coaction
  letI := X.coaction
  let T : Hom ℂ (C₀) (U.V ⊗[ℂ] W.V) X.V := ⟨E.toLinearMap,hc⟩
  exact ⟨U,W,hU,iU,hW,iW,T,E.bijective,hL⟩

end ClassicalFPP.SectionFour.AlgebraicProduct
