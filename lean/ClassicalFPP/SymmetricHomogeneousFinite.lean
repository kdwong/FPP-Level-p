import ClassicalFPP.SymmetricHomogeneousPair
import ClassicalFPP.PolynomialEulerHomogeneous
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! Finite-dimensional homogeneous symmetric coefficients. -/

noncomputable section
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
  {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ X.V)

local notation "S" => SymmetricAlgebra ℂ X.V
local notation "ι" => SymmetricAlgebra.ι ℂ X.V
local notation "E" => SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ X.V)
local notation "e" => SymmetricAlgebra.equivMvPolynomial b

/-- In any basis, the Euler derivation on the symmetric algebra is
the polynomial Euler derivation. -/
theorem symmetricEuler_coordinates (a : S) :
    (e) (E a) = PolynomialEuler.euler ((e) a) := by
  have hι : ∀ v : X.V, (e) (ι v) = PolynomialEuler.euler ((e) (ι v)) := by
    have he : (e).toLinearMap.comp ι =
        PolynomialEuler.euler.toLinearMap.comp ((e).toLinearMap.comp ι) := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        SymmetricAlgebra.equivMvPolynomial_ι_apply]
      exact (PolynomialEuler.euler_X i).symm
    exact LinearMap.congr_fun he
  induction a using SymmetricAlgebra.induction with
  | algebraMap c => rw [Derivation.map_algebraMap, map_zero, (e).commutes, Derivation.map_algebraMap]
  | «ι» v => rw [SymmetricAlgebraDerivation.extension_ι, LinearMap.id_apply]; exact hι v
  | add a c ha hc => simp only [map_add, ha, hc]
  | mul a c ha hc =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hc]

/-- Homogeneous symmetric coefficients map to the usual homogeneous
polynomials of the same degree. -/
def symmetricHomogeneousCoordinates (n : ℕ) :
    (symmetricHomogeneous X n).V →ₗ[ℂ] homogeneousSubmodule I ℂ n :=
  (((e).toLinearMap).comp (symmetricHomogeneousSubmodule X n).inclusion).codRestrict
    (homogeneousSubmodule I ℂ n) (fun v ↦ by
      apply (PolynomialEuler.euler_eq_smul_iff n ((e) v.val)).mp
      have hv := (mem_symmetricHomogeneousSubmodule X n v.val).mp v.property
      rw [← symmetricEuler_coordinates X b, hv, map_smul])

theorem symmetricHomogeneousCoordinates_injective (n : ℕ) :
    Function.Injective (symmetricHomogeneousCoordinates X b n) := by
  intro v w h
  apply Subtype.ext
  apply (e).injective
  exact congrArg (fun z : homogeneousSubmodule I ℂ n ↦ z.val) h

/-- Every homogeneous symmetric coefficient of a finite-dimensional
joint module is finite-dimensional. -/
instance symmetricHomogeneous_finite [FiniteDimensional ℂ X.V] (n : ℕ) :
    FiniteDimensional ℂ (symmetricHomogeneous X n).V := by
  let b := Module.finBasis ℂ X.V
  letI : Module.Finite ℂ (homogeneousSubmodule (Fin (Module.finrank ℂ X.V)) ℂ n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ ℂ n)
  exact Module.Finite.of_injective (symmetricHomogeneousCoordinates X b n)
    (symmetricHomogeneousCoordinates_injective X b n)

end ClassicalFPP.Representations
