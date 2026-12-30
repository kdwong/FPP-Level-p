import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic

/-! The centre of a tensor product of complex algebras. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen

variable (A B : Type*) [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
local notation "Z" => Subalgebra.center ℂ
local notation "m" => Algebra.TensorProduct.map

theorem tensor_center_injective :
    Function.Injective (m (Z A).val (Z B).val) := by
  let _ := Module.Free.of_divisionRing ℂ A
  let _ := Module.Free.of_divisionRing ℂ (Z B)
  exact TensorProduct.map_injective_of_flat_flat (Z A).val.toLinearMap (Z B).val.toLinearMap
    Subtype.val_injective Subtype.val_injective

/-- A central tensor is a finite sum of products of central elements,
without any finite-dimensionality assumption on either algebra. -/
theorem tensor_center_lift (z : A ⊗[ℂ] B) (hz : z ∈ Z (A ⊗[ℂ] B)) :
    ∃ u : (Z A) ⊗[ℂ] (Z B), m (Z A).val (Z B).val u = z := by
  let _ := Module.Free.of_divisionRing ℂ A
  let _ := Module.Free.of_divisionRing ℂ B
  let _ := Module.Free.of_divisionRing ℂ (Z A)
  let i := m (Z A).val (AlgHom.id ℂ B)
  let j := m (AlgHom.id ℂ (Z A)) (Z B).val
  have hi : Function.Injective i :=
    TensorProduct.map_injective_of_flat_flat (Z A).val.toLinearMap (LinearMap.id (M := B))
      Subtype.val_injective Function.injective_id
  have hm : z ∈ i.range := by
    dsimp only [i]
    rw [← Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct]
    exact (Subalgebra.mem_centralizer_iff _).mpr fun a _ ↦ Subalgebra.mem_center_iff.mp hz a
  obtain ⟨w,hw⟩ := hm
  change i w = z at hw
  have hn : w ∈ j.range := by
    dsimp only [j]
    rw [← Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct]
    apply (Subalgebra.mem_centralizer_iff _).mpr
    intro a _
    apply hi
    rw [map_mul,map_mul,hw]
    exact Subalgebra.mem_center_iff.mp hz _
  obtain ⟨u,hu⟩ := hn
  change j u = w at hu
  refine ⟨u,?_⟩
  have eq : m (Z A).val (Z B).val = i.comp j := by
    apply AlgHom.ext
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y => simp [i,j]
  rw [eq,AlgHom.comp_apply,hu,hw]

end ClassicalFPP.SectionTen
