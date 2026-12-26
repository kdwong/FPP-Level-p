import ClassicalFPP.SectionSixExteriorLift
import ClassicalFPP.SectionSixTypeProjections

/-! Equivariant exterior multiplication and contraction for the defining representation. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {j r : ℕ}

open Representation
variable {K : Type} [Group K]

/-- Exterior powers with the given group action. -/
def columnAction (ρ : Representation ℂ K V) (n : ℕ) :
    Representation ℂ K (⋀[ℂ]^n V) where
  toFun k := exteriorPower.map n (ρ k)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' k l := by rw [map_mul]; exact exteriorPower.map_comp _ _

def insertionLinear (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    V →ₗ[ℂ] (⋀[ℂ]^n V) →ₗ[ℂ] ⋀[ℂ]^(n + 1) V where
  toFun x := exteriorInsertion x n
  map_add' x y := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    simp only [LinearMap.add_apply, Submodule.coe_add, insertion_coe, map_add, add_mul]
  map_smul' c x := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, insertion_coe,
      map_smul, smul_mul_assoc, RingHom.id_apply]

def contractionLinear (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Dual ℂ V →ₗ[ℂ] (⋀[ℂ]^(n + 1) V) →ₗ[ℂ] ⋀[ℂ]^n V where
  toFun d := exteriorContraction d n
  map_add' f g := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (n + 1) V)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.add_apply, exteriorContraction_apply, add_smul, smul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (n + 1) V)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.smul_apply, RingHom.id_apply, exteriorContraction_apply,
      smul_eq_mul, mul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Naturality of contraction with respect to pullback of covectors. -/
theorem contract_natural (L : V →ₗ[ℂ] W) (f : Dual ℂ W) (u : ⋀[ℂ]^(j + 1) V) :
    exteriorContraction f j (exteriorPower.map (j + 1) L u) =
      exteriorPower.map j L (exteriorContraction (f.comp L) j u) := by
  have h : (exteriorContraction f j).comp (exteriorPower.map (j + 1) L) =
      (exteriorPower.map j L).comp (exteriorContraction (f.comp L) j) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (j + 1) V)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorContraction_apply,
      Function.comp_apply, map_sum, map_zsmul, map_smul]
    rfl
  exact LinearMap.congr_fun h u

/-- The exterior Pieri map for adding one box in the first column. -/
def wedgeIntertwiner (ρ : Representation ℂ K V) (n : ℕ) :
    (ρ.tprod (columnAction ρ n)).IntertwiningMap (columnAction ρ (n + 1)) :=
  ⟨TensorProduct.lift (insertionLinear V n), fun k ↦ by
    apply TensorProduct.ext'
    intro x v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
    exact (insert_natural (ρ k) x v).symm⟩

/-- The orthogonal Pieri map for deleting one box in the first column. -/
def contractionIntertwiner (ρ : Representation ℂ K V) (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ k x y, B (ρ k x) (ρ k y) = B x y) (n : ℕ) :
    (ρ.tprod (columnAction ρ (n + 1))).IntertwiningMap (columnAction ρ n) :=
  ⟨TensorProduct.lift ((contractionLinear V n).comp B), fun k ↦ by
    apply TensorProduct.ext'
    intro x v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
    have h : (B (ρ k x)).comp (ρ k) = B x := LinearMap.ext (fun y ↦ hB k x y)
    have he := contract_natural (ρ k) (B (ρ k x)) v
    rw [h] at he
    exact he⟩

end ClassicalFPP.SectionSix
