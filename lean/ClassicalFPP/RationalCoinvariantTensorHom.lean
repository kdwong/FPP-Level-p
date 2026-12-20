import ClassicalFPP.CompactExteriorCoinvariantDuality
import ClassicalFPP.RegularHomTensor

noncomputable section

open TauCeti.Comodule ClassicalFPP.CompactHecke
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

/-- Rational compact coinvariants of a tensor with a finite contragredient
are the equivariant maps from the original finite module. -/
def rightDualCoinvariantHomEquiv :
    letI := finiteDual c hB
    letI := d
    letI := tensor ℂ B U (Module.Dual ℂ W)
    RationalCoinvariants (C := B) (V := U ⊗[ℂ] Module.Dual ℂ W) ≃ₗ[ℂ] Hom ℂ B W U := by
  letI := finiteDual c hB
  letI := d
  letI := c
  let s := tensor ℂ B U (Module.Dual ℂ W)
  letI := s
  let t := dualHomComodule c d hB
  exact (coinvariantsEquivInvariants D hD i₀ h₀).trans
    ((invariantLinearEquiv s t (TensorProduct.comm ℂ U (Module.Dual ℂ W))
      (tensorComm_colinear d (finiteDual c hB) hB)).trans
        (invariantTensorHomEquiv c d hB))

@[simp] theorem rightDualCoinvariantHomEquiv_mkQ (z : U ⊗[ℂ] Module.Dual ℂ W) :
    letI := finiteDual c hB
    letI := d
    letI := c
    letI := tensor ℂ B U (Module.Dual ℂ W)
    (rightDualCoinvariantHomEquiv c d hB D hD i₀ h₀ ((coinvariantRelations B _).mkQ z)).toLinearMap =
      dualTensorHom ℂ W U ((TensorProduct.comm ℂ U (Module.Dual ℂ W))
        (averageAtTrivial D hD i₀ z)) := rfl

end ClassicalFPP.RationalComodule
