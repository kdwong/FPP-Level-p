import ClassicalFPP.CompactTraceAveraging
import ClassicalFPP.RationalCoinvariantTensorHom

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]

private theorem dualTensorHom_postcomp (A : U →ₗ[ℂ] W) (x : U ⊗[ℂ] Module.Dual ℂ W) :
    A.comp (dualTensorHom ℂ W U ((TensorProduct.comm ℂ U (Module.Dual ℂ W)) x)) =
      dualTensorHom ℂ W W ((TensorProduct.comm ℂ W (Module.Dual ℂ W))
        (TensorProduct.map A LinearMap.id x)) := by
  induction x using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul u φ => ext t; simp [dualTensorHom_apply]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]

/-- The contraction against an actual rational adjoint is the trace of
its composite with the ORIGINAL normalized multiplicity map. -/
theorem trace_comp_rightDualCoinvariantHomEquiv_mkQ
    (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
    (hB : AlgebraicPointsSeparate B)
    (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B)) :
    letI := c
    letI := d
    letI := finiteDual c hB
    letI := tensor ℂ B U (Module.Dual ℂ W)
    ∀ (A : Hom ℂ B U W) (x : U ⊗[ℂ] Module.Dual ℂ W),
      LinearMap.trace ℂ W (A.toLinearMap.comp
        (rightDualCoinvariantHomEquiv c d hB D hD i₀ h₀
          ((CompactHecke.coinvariantRelations B _).mkQ x)).toLinearMap) =
        contractRight ℂ W (TensorProduct.map A.toLinearMap LinearMap.id x) := by
  letI := c
  letI := d
  letI := finiteDual c hB
  letI := tensor ℂ B U (Module.Dual ℂ W)
  letI := tensor ℂ B W (Module.Dual ℂ W)
  intro A x
  let m := Hom.tensorMap A (Hom.id ℂ B (Module.Dual ℂ W))
  have hm : m.toLinearMap = TensorProduct.map A.toLinearMap LinearMap.id := rfl
  have ha := CompactHecke.map_averageAtTrivial D hD i₀ m x
  have ha' : TensorProduct.map A.toLinearMap LinearMap.id (CompactHecke.averageAtTrivial D hD i₀ x) =
      CompactHecke.averageAtTrivial D hD i₀ (TensorProduct.map A.toLinearMap LinearMap.id x) := by
    simpa only [hm] using ha
  have hf := rightDualCoinvariantHomEquiv_mkQ c d hB D hD i₀ h₀ x
  have he : A.toLinearMap.comp
      (rightDualCoinvariantHomEquiv c d hB D hD i₀ h₀
        ((CompactHecke.coinvariantRelations B _).mkQ x)).toLinearMap =
      dualTensorHom ℂ W W ((TensorProduct.comm ℂ W (Module.Dual ℂ W))
        (CompactHecke.averageAtTrivial D hD i₀ (TensorProduct.map A.toLinearMap LinearMap.id x))) := by
    exact (congrArg (fun F : W →ₗ[ℂ] U ↦ A.toLinearMap.comp F) hf).trans
      ((dualTensorHom_postcomp A.toLinearMap (CompactHecke.averageAtTrivial D hD i₀ x)).trans
        (congrArg (fun y ↦ dualTensorHom ℂ W W ((TensorProduct.comm ℂ W (Module.Dual ℂ W)) y)) ha'))
  exact (congrArg (LinearMap.trace ℂ W) he).trans
    (trace_dualTensorHom_averageAtTrivial c hB D hD i₀ h₀
      (TensorProduct.map A.toLinearMap LinearMap.id x))

end ClassicalFPP.RationalComodule

