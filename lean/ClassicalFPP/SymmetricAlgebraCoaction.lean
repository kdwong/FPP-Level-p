import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingCoaction
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! Rational coactions on symmetric algebras. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.SymmetricAlgebraCoaction

variable {B V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

local notation "S" => SymmetricAlgebra ℂ V
local notation "ι" => SymmetricAlgebra.ι ℂ V
local notation "aMap" => Algebra.TensorProduct.map

variable (d : TauCeti.Comodule ℂ B V)

/-- The rational coaction on the generators extends multiplicatively
to the symmetric algebra. -/
def algebraMap : S →ₐ[ℂ] S ⊗[ℂ] B :=
  SymmetricAlgebra.lift (((ι).rTensor B).comp d.coact)

@[simp] theorem algebraMap_ι (v : V) :
    algebraMap d (ι v) = (ι).rTensor B (d.coact v) :=
  SymmetricAlgebra.lift_ι_apply _ v

theorem algebraMap_comp_ι :
    (algebraMap d).toLinearMap.comp ι = ((ι).rTensor B).comp d.coact :=
  LinearMap.ext (algebraMap_ι d)

private theorem algHom_ext_ι {C : Type*} [CommRing C] [Algebra ℂ C]
    {F G : S →ₐ[ℂ] C} (h : ∀ v : V, F (ι v) = G (ι v)) : F = G :=
  SymmetricAlgebra.algHom_ext (LinearMap.ext h)

/-- The multiplicative extension satisfies the coassociativity and
counit identities. -/
@[implicit_reducible] def comodule : TauCeti.Comodule ℂ B S where
  coact := (algebraMap d).toLinearMap
  coassoc := by
    let D := algebraMap d
    let E := AlgHom.id ℂ B
    let F := AlgHom.id ℂ S
    let Δ := Bialgebra.comulAlgHom ℂ B
    let A := Algebra.TensorProduct.assoc ℂ ℂ ℂ S B B
    have hh : A.toAlgHom.comp ((aMap D E).comp D) = (aMap F Δ).comp D := by
      apply algHom_ext_ι
      intro v
      change TensorProduct.assoc ℂ S B B (D.toLinearMap.rTensor B (D (ι v))) =
        (Coalgebra.comul.lTensor S) (D (ι v))
      rw [algebraMap_ι, ← LinearMap.rTensor_comp_apply, algebraMap_comp_ι,
        LinearMap.rTensor_comp_apply]
      have ea := (TensorProduct.map_map_assoc ι (LinearMap.id : B →ₗ[ℂ] B) LinearMap.id
        (d.coact.rTensor B (d.coact v))).symm
      simp only [← LinearMap.rTensor_def, LinearMap.rTensor_id] at ea
      rw [ea]
      let _ := d
      rw [TauCeti.Comodule.coassoc_apply]
      exact LinearMap.congr_fun
        ((LinearMap.rTensor_comp_lTensor V ι Coalgebra.comul).trans
          (LinearMap.lTensor_comp_rTensor V ι Coalgebra.comul).symm) (d.coact v)
    exact congrArg AlgHom.toLinearMap hh
  lTensor_counit_comp_coact := by
    let D := algebraMap d
    let F := AlgHom.id ℂ S
    let ε := Bialgebra.counitAlgHom ℂ B
    let J : S →ₐ[ℂ] S ⊗[ℂ] ℂ := Algebra.TensorProduct.includeLeft
    have hh : (aMap F ε).comp D = J := by
      apply algHom_ext_ι
      intro v
      change (Coalgebra.counit.lTensor S) (D (ι v)) = ι v ⊗ₜ[ℂ] (1 : ℂ)
      rw [algebraMap_ι]
      have h := LinearMap.congr_fun
        ((LinearMap.lTensor_comp_rTensor V ι Coalgebra.counit).trans
          (LinearMap.rTensor_comp_lTensor V ι Coalgebra.counit).symm) (d.coact v)
      change (Coalgebra.counit.lTensor S) ((ι).rTensor B (d.coact v)) =
        (ι).rTensor ℂ (Coalgebra.counit.lTensor V (d.coact v)) at h
      let _ := d
      rw [TauCeti.Comodule.lTensor_counit_coact, LinearMap.rTensor_tmul] at h
      exact h
    exact congrArg AlgHom.toLinearMap hh

/-- The inclusion of the defining module is rationally equivariant. -/
def generatorHom :
    letI := d
    letI := comodule d
    TauCeti.Comodule.Hom ℂ B V S := by
  let _ := d
  let _ := comodule d
  exact ⟨ι, (algebraMap_comp_ι d).symm⟩

end ClassicalFPP.SymmetricAlgebraCoaction

