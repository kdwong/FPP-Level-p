import ClassicalFPP.RationalCoinvariantTensorHom
import ClassicalFPP.RationalFiniteDualMap

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B V W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U]

private theorem dualTensorHom_precomp (f : V →ₗ[ℂ] W) (x : U ⊗[ℂ] Module.Dual ℂ W) :
    dualTensorHom ℂ V U ((TensorProduct.comm ℂ U (Module.Dual ℂ V))
      (TensorProduct.map LinearMap.id f.dualMap x)) =
      (dualTensorHom ℂ W U ((TensorProduct.comm ℂ U (Module.Dual ℂ W)) x)).comp f := by
  induction x using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul u φ => ext v; simp [dualTensorHom_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]

/-- The original normalized rational multiplicity map commutes with
precomposition by an actual rational morphism. -/
theorem rightDualCoinvariantHomEquiv_precomp_mkQ
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (e : TauCeti.Comodule ℂ B U) (hB : AlgebraicPointsSeparate B)
    (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B)) :
    letI := c
    letI := d
    letI := e
    letI := finiteDual c hB
    letI := finiteDual d hB
    letI := tensor ℂ B U (Module.Dual ℂ V)
    letI := tensor ℂ B U (Module.Dual ℂ W)
    ∀ (f : Hom ℂ B V W) (x : U ⊗[ℂ] Module.Dual ℂ W),
      (rightDualCoinvariantHomEquiv c e hB D hD i₀ h₀
        ((CompactHecke.coinvariantRelations B _).mkQ
          (TensorProduct.map LinearMap.id f.toLinearMap.dualMap x))).toLinearMap =
        (rightDualCoinvariantHomEquiv d e hB D hD i₀ h₀
          ((CompactHecke.coinvariantRelations B _).mkQ x)).toLinearMap.comp f.toLinearMap := by
  letI := c
  letI := d
  letI := e
  letI := finiteDual c hB
  letI := finiteDual d hB
  letI := tensor ℂ B U (Module.Dual ℂ V)
  letI := tensor ℂ B U (Module.Dual ℂ W)
  intro f x
  let m := Hom.tensorMap (Hom.id ℂ B U) (finiteDualHom c d hB f)
  have hm : m.toLinearMap = TensorProduct.map LinearMap.id f.toLinearMap.dualMap := rfl
  have ha := CompactHecke.map_averageAtTrivial D hD i₀ m x
  have ha' : CompactHecke.averageAtTrivial D hD i₀
      (TensorProduct.map LinearMap.id f.toLinearMap.dualMap x) =
      TensorProduct.map LinearMap.id f.toLinearMap.dualMap
        (CompactHecke.averageAtTrivial D hD i₀ x) := by
    simpa only [hm] using ha.symm
  rw [rightDualCoinvariantHomEquiv_mkQ, rightDualCoinvariantHomEquiv_mkQ, ha']
  exact dualTensorHom_precomp f.toLinearMap _

end ClassicalFPP.RationalComodule

