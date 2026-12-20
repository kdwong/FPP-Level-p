import ClassicalFPP.RationalJointCentralizer
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Eigenspaces of rationally fixed adjoint elements are rational submodules. -/

noncomputable section
open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

/-- The adjoint operator of a rationally fixed vector, shifted by a scalar,
is a morphism of rational modules. -/
def fixedAdjointShiftHom (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) (a : ℂ) :
    letI := c
    TauCeti.Comodule.Hom ℂ B g g := by
  letI := c
  let f := fixedAdjointHom c hbr Y hY
  let T : g →ₗ[ℂ] g := f.toLinearMap - a • LinearMap.id
  refine ⟨T, ?_⟩
  apply LinearMap.ext
  intro x
  change (T.rTensor B) (c.coact x) = c.coact (T x)
  dsimp only [T]
  simp only [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul]
  exact congrArg (fun z => z - a • c.coact x) (f.map_coact_apply x)

/-- The eigenspace of a rationally fixed adjoint element carries the
restricted rational coaction, for every complex eigenvalue. -/
def fixedAdjointEigenspace (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) (a : ℂ) :
    letI := c
    TauCeti.Subcomodule ℂ B g := by
  letI := c
  exact kernel (fixedAdjointShiftHom c hbr Y hY a)

theorem fixedAdjointEigenspace_toSubmodule (c : TauCeti.Comodule ℂ B g)
    (hbr : EnvelopingCoaction.PreservesBracket c)
    (Y : g) (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) (a : ℂ) :
    letI := c
    (fixedAdjointEigenspace c hbr Y hY a).toSubmodule =
      (LieAlgebra.ad ℂ g Y).eigenspace a := by
  letI := c
  change LinearMap.ker (LieAlgebra.ad ℂ g Y - a • LinearMap.id) = _
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

end ClassicalFPP.RationalComodule
