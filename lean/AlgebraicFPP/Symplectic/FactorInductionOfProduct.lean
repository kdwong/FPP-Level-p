import AlgebraicFPP.Symplectic.FactorInduction
import AlgebraicFPP.Symplectic.TranslationInduction
import AlgebraicFPP.Symplectic.ExteriorFirstFactor

/-! The first-factor assertion from product coordinates on the two pairs. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
  {i : U.l →ₗ⁅ℂ⁆ R.l} {j : (ℂ ⊗[ℝ] g₁) → Q.l}

/-- A direct product decomposition of the nested parabolic gives the
first-factor induction formula. Only connectedness of the first compact
Levi and the geometric product identities enter. -/
theorem InducesOnFactor.of_product
    (a : B₁ ≃ₐc[ℂ] (ℂ ⊗[ℝ] I)) (d : ExteriorRelative N.relative (U.translated a) S)
    (hc : ∀ x : B₁, x * x = x → x = 0 ∨ x = 1)
    (hi : ∀ x, i x = d.levi (x,0)) (hj : ∀ x, j x = d.lie (x,0)) :
    InducesOnFactor N U i j := by
  intro V hV hv
  have ha := ProperThetaStableParabolic.translated_connected a hc
  obtain ⟨Z,hZ,iz,⟨f,hf,hL⟩,W,_,_,e,he⟩ :=
    d.first_factor ha Q.levi_preservesBracket V hV hv
  obtain ⟨M,hM,im,⟨b,hb⟩,t,ht,hl⟩ := U.translated_induction a Z hZ iz
  refine ⟨M,hM,im,⟨b.toLinearMap.comp f,?_,?_⟩,W.V,_,_,
    (t.rTensor W.V).comp e.toLinearMap,
    (Module.Flat.rTensor_preserves_injective_linearMap t ht).comp e.injective,?_⟩
  · intro hz
    apply hf
    exact LinearMap.ext fun v ↦ b.injective
      ((LinearMap.congr_fun hz v).trans (map_zero b).symm)
  · intro x v
    change b (f (V.action (i x) v)) = M.action x (b (f v))
    rw [hi,hL,hb]
  · intro x v
    let D := (U.translated a).rightCohomologicalInduction (U.translated a).degree Z
    let F := U.rightCohomologicalInduction U.degree M
    have ht' (w : D.V ⊗[ℂ] W.V) :
        t.rTensor W.V ((D.action x).rTensor W.V w) =
          (F.action x).rTensor W.V (t.rTensor W.V w) := by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero,map_zero,map_zero]
      | add u w hu hw => rw [map_add,map_add,hu,hw,map_add,map_add]
      | tmul u w =>
        rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]
        exact congrArg (fun z : F.V ↦ z ⊗ₜ[ℂ] w) (hl x u)
    change t.rTensor W.V (e (((N.relative.rightInductionFunctor Q.levi_preservesBracket
      N.relative.degree).obj V).action (j x) v)) =
        (F.action x).rTensor W.V (t.rTensor W.V (e v))
    rw [hj,he]
    exact ht' _

end ClassicalFPP.SectionFour
