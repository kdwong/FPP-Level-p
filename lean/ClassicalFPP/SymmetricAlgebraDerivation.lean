import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Data.Complex.Basic

/-! Extension of endomorphisms to derivations of a symmetric algebra. -/

noncomputable section

namespace ClassicalFPP.SymmetricAlgebraDerivation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "S" => SymmetricAlgebra ℂ V
local notation "ι" => SymmetricAlgebra.ι ℂ V

private def squareZeroLift (T : Module.End ℂ V) : S →ₐ[ℂ] TrivSqZeroExt S S :=
  SymmetricAlgebra.lift
    (((TrivSqZeroExt.inlAlgHom ℂ S S).toLinearMap.comp ι) +
      (((TrivSqZeroExt.inrHom S S).restrictScalars ℂ).comp ((ι).comp T)))

private theorem squareZeroLift_fst (T : Module.End ℂ V) (a : S) :
    (squareZeroLift T a).fst = a := by
  have h : (TrivSqZeroExt.fstHom ℂ S S).comp (squareZeroLift T) = AlgHom.id ℂ S := by
    apply SymmetricAlgebra.algHom_ext
    ext v
    simp [squareZeroLift, SymmetricAlgebra.lift_ι_apply]
  exact DFunLike.congr_fun h a

/-- An endomorphism of the defining space extends to the unique
derivation with the prescribed values on the linear generators. -/
def extension (T : Module.End ℂ V) : Derivation ℂ S S where
  toLinearMap := ((TrivSqZeroExt.sndHom S S).restrictScalars ℂ).comp
    (squareZeroLift T).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (squareZeroLift T (a * b)).snd =
      a * (squareZeroLift T b).snd + b * (squareZeroLift T a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, squareZeroLift_fst, squareZeroLift_fst]
    simp [mul_comm]

@[simp] theorem extension_ι (T : Module.End ℂ V) (v : V) :
    extension T (ι v) = ι (T v) := by
  change (squareZeroLift T (ι v)).snd = _
  simp [squareZeroLift, SymmetricAlgebra.lift_ι_apply]

/-- Derivations of a symmetric algebra are determined by their values
on the defining space. -/
theorem ext_ι {D E : Derivation ℂ S S} (h : ∀ v : V, D (ι v) = E (ι v)) : D = E := by
  apply Derivation.ext
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | «ι» v => exact h v
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [Derivation.leibniz, ha, hb]

attribute [local instance] LieRing.ofAssociativeRing

/-- The extension to the symmetric algebra respects addition, scalar
multiplication, and Lie brackets. -/
def lieHom : Module.End ℂ V →ₗ⁅ℂ⁆ Derivation ℂ S S where
  toFun := extension
  map_add' T U := by
    apply ext_ι
    intro v
    simp only [extension_ι, LinearMap.add_apply, map_add, Derivation.add_apply]
  map_smul' c T := by
    apply ext_ι
    intro v
    simp only [extension_ι, LinearMap.smul_apply, map_smul, Derivation.smul_apply,
      RingHom.id_apply]
  map_lie' {T U} := by
    apply ext_ι
    intro v
    simp only [extension_ι, Derivation.commutator_apply, Ring.lie_def,
      LinearMap.sub_apply, Module.End.mul_apply, map_sub]

end ClassicalFPP.SymmetricAlgebraDerivation
