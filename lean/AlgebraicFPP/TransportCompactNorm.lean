import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCompactWeights
import AlgebraicFPP.TransportRealAdjoint
import AlgebraicFPP.CompactPair

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule
open scoped Classical

namespace CompactWeightData
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair B h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "W" => D.transported t hs

/-- The normalization of the compact weights uses the ambient Killing
form. The same positive constant therefore works in real coordinates. -/
theorem hasKillingNorm_transported (hD : D.HasKillingNorm)
    (f : g ≃ₗ⁅ℝ⁆ h) (hf : ∀ T : D.h,
      complexificationLieEquiv f (t.e T).val.val = T.val.val) :
    (W).HasKillingNorm := by
  let F := complexificationLieEquiv f
  have hF : Function.Injective F := F.injective
  have hκ (x : ℂ ⊗[ℝ] g) :
      F (complexificationConjugation g x) = complexificationConjugation h (F x) :=
    CartanPair.realLieConjugation_natural f x
  change ∀ T : D.h, F (t.e T).val.val = T.val.val at hf
  constructor
  · intro Y
    obtain ⟨T,hT⟩ := t.e.surjective Y
    obtain ⟨S,hS⟩ := hD.1 T
    refine ⟨t.e S,hF ?_⟩
    change F (t.e S).val.val = F (complexificationConjugation g (Y : H).val.val)
    have ht : t.e T = (Y : H) := hT
    rw [← ht,hκ,hf,hf,hS]
  · obtain ⟨c,hc,he⟩ := hD.2
    refine ⟨c,hc,?_⟩
    intro μ
    obtain ⟨T,hT,ht⟩ := he (D.restrictWeight t μ)
    refine ⟨t.e T,?_,?_⟩
    · intro Y
      obtain ⟨S,hS⟩ := t.e.surjective Y
      have hs : t.e S = (Y : H) := hS
      change μ (Y : H) = killingForm ℂ (ℂ ⊗[ℝ] g) (t.e T).val.val (Y : H).val.val
      rw [← hs, ← killingForm_of_equiv_apply F,hf,hf]
      exact hT S
    · change D.weightForm (D.restrictWeight t μ) (D.restrictWeight t μ) =
        -c * (killingForm ℂ (ℂ ⊗[ℝ] g) (t.e T).val.val
          (complexificationConjugation g (t.e T).val.val)).re
      rw [← killingForm_of_equiv_apply F,hκ,hf,ht]

end CompactWeightData
end ClassicalFPP
