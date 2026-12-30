import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The canonical inclusion of a symmetric tensor power in the symmetric algebra. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SymmetricPowerAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "S" => SymmetricAlgebra ℂ V
local notation "ι" => SymmetricAlgebra.ι ℂ V

private def productMultilinear (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n ↦ V) S :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin n) S).compLinearMap (fun _ ↦ ι)

private theorem productMultilinear_perm (n : ℕ) (e : Equiv.Perm (Fin n)) (v : Fin n → V) :
    productMultilinear n (v ∘ e) = productMultilinear n v := by
  change (∏ i, ι (v (e i))) = ∏ i, ι (v i)
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- The canonical map sending a symmetric tensor to the product of its
linear generators in the symmetric algebra. -/
def inclusion (n : ℕ) : Sym[ℂ]^n V →ₗ[ℂ] S :=
  Classical.choose (existsUnique_symmetricPower_lift
    (productMultilinear n) (productMultilinear_perm n))

@[simp] theorem inclusion_tprod (n : ℕ) (v : Fin n → V) :
    inclusion n (SymmetricPower.tprod ℂ v) = ∏ i, ι (v i) :=
  (Classical.choose_spec (existsUnique_symmetricPower_lift
    (productMultilinear n) (productMultilinear_perm n))).1 v

/-- Evaluation in the symmetric algebra agrees with the already
constructed diagonal evaluation of symmetric tensors. -/
theorem evaluation_comp (n : ℕ)
    (A : Module.Dual ℂ V → Module.Dual ℂ (Sym[ℂ]^n V))
    (hA : ∀ (f : Module.Dual ℂ V) (v : Fin n → V),
      A f (SymmetricPower.tprod ℂ v) = ∏ i, f (v i)) (f : Module.Dual ℂ V) :
    (SymmetricAlgebra.lift f).toLinearMap.comp (inclusion n) = A f := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
  intro v
  rw [LinearMap.comp_apply, inclusion_tprod, hA]
  change SymmetricAlgebra.lift f (∏ i, ι (v i)) = ∏ i, f (v i)
  simp only [map_prod, SymmetricAlgebra.lift_ι_apply]

/-- The canonical homogeneous symmetric tensor map is injective, by
the existing separation theorem for diagonal evaluations. -/
theorem inclusion_injective [FiniteDimensional ℂ V] (n : ℕ) :
    Function.Injective (inclusion (V := V) n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  change z = 0
  have hz0 : inclusion n z = 0 := hz
  obtain ⟨A, hA, hsep⟩ := exists_symmetricPower_diagonal_evaluation (V := V) n
  apply hsep (⊤ : Submodule ℤ (Module.Dual ℂ V))
    (Module.finBasis ℂ (Module.Dual ℂ V)) (fun _ ↦ Submodule.mem_top) z
  intro f _
  calc
    A f z = SymmetricAlgebra.lift f (inclusion n z) :=
      (LinearMap.congr_fun (evaluation_comp n A hA f) z).symm
    _ = 0 := by rw [hz0, map_zero]

end ClassicalFPP.SymmetricPowerAlgebra
