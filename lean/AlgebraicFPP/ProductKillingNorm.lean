import SharedGK.Modules.Basic
import AlgebraicFPP.ProductData
import AlgebraicFPP.CompactPair

/-! A common Killing normalization on a product of compact Cartans. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
    {P : CartanPair A g} {Q : CartanPair B h}
    (D : CompactWeightData P) (E : CompactWeightData Q)

local notation "H₀" => productCompactCartan P Q D.h E.h
local notation "e₀" => productCompactCartanEquiv P Q D.h E.h
local notation "f₀" => productComplexificationLieEquiv g h

private theorem compact_cartan_components (x : H₀) :
    (f₀) x.val.val = (((e₀) x).1.val.val, ((e₀) x).2.val.val) :=
  (productCompactLieEquiv_apply P Q x.val).symm

private theorem cartan_product_conjugation (x : ℂ ⊗[ℝ] (g × h)) :
    (f₀) (complexificationConjugation (g × h) x) =
      (complexificationConjugation g ((f₀) x).1,complexificationConjugation h ((f₀) x).2) :=
  CompactRealization.product_conjugation x

private theorem compact_cartan_conjugate
    (hD : D.HasKillingNorm) (hE : E.HasKillingNorm) (x : H₀) :
    ∃ y : H₀, y.val.val = complexificationConjugation (g × h) x.val.val := by
  obtain ⟨u,hu⟩ := hD.1 ((e₀) x).1
  obtain ⟨v,hv⟩ := hE.1 ((e₀) x).2
  refine ⟨(e₀).symm (u,v), (f₀).injective ?_⟩
  change (f₀) ((e₀).symm (u,v)).val.val = (f₀) (complexificationConjugation (g × h) x.val.val)
  rw [cartan_product_conjugation,compact_cartan_components D E,
    compact_cartan_components D E,LieEquiv.apply_symm_apply]
  exact Prod.ext hu hv

private theorem compact_cartan_pairing (x y : H₀) :
    killingForm ℂ (ℂ ⊗[ℝ] (g × h)) x.val.val y.val.val =
      killingForm ℂ (ℂ ⊗[ℝ] g) ((e₀) x).1.val.val ((e₀) y).1.val.val +
      killingForm ℂ (ℂ ⊗[ℝ] h) ((e₀) x).2.val.val ((e₀) y).2.val.val := by
  rw [← killingForm_of_equiv_apply (f₀), killingForm_product_apply,
    compact_cartan_components D E,compact_cartan_components D E]

private theorem compact_cartan_length (x : H₀) :
    killingForm ℂ (ℂ ⊗[ℝ] (g × h)) x.val.val
      (complexificationConjugation (g × h) x.val.val) =
    killingForm ℂ (ℂ ⊗[ℝ] g) ((e₀) x).1.val.val
      (complexificationConjugation g ((e₀) x).1.val.val) +
    killingForm ℂ (ℂ ⊗[ℝ] h) ((e₀) x).2.val.val
      (complexificationConjugation h ((e₀) x).2.val.val) := by
  rw [← killingForm_of_equiv_apply (f₀),killingForm_product_apply,
    cartan_product_conjugation,compact_cartan_components D E]

/-- The two factors need not use the same multiple of the Killing
norm. Multiplication by their inverse scales gives a common norm. -/
theorem product_killing_norm (hD : D.HasKillingNorm) (hE : E.HasKillingNorm) :
    ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      (productCompactWeightData D E ha hb).HasKillingNorm := by
  obtain ⟨c,hc,hd⟩ := hD.2
  obtain ⟨d,hd',he⟩ := hE.2
  refine ⟨c⁻¹,d⁻¹,inv_pos.mpr hc,inv_pos.mpr hd',
    compact_cartan_conjugate D E hD hE,1,one_pos,?_⟩
  intro μ
  obtain ⟨⟨α,β⟩,rfl⟩ := (productCompactWeightEquiv P Q D.h E.h).surjective μ
  obtain ⟨x,hx,hc₁⟩ := hd α
  obtain ⟨y,hy,hc₂⟩ := he β
  refine ⟨(e₀).symm (x,y),?_,?_⟩
  · intro T
    change productCompactWeightEquiv P Q D.h E.h (α,β) T = _
    rw [productCompactWeightEquiv_apply,compact_cartan_pairing D E,
      LieEquiv.apply_symm_apply,hx,hy]
  · change productCompactWeightForm D E c⁻¹ d⁻¹ _ _ = _
    rw [productCompactWeightForm_apply,compact_cartan_length D E,LieEquiv.apply_symm_apply]
    dsimp only
    rw [hc₁,hc₂,Complex.add_re,← mul_assoc,← mul_assoc,mul_neg,inv_mul_cancel₀ hc.ne',
      mul_neg,inv_mul_cancel₀ hd'.ne']
    ring

end ClassicalFPP.ABPTV
