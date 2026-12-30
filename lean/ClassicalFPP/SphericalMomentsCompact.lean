import ClassicalFPP.SphericalMomentsFields
import ClassicalFPP.SphericalMomentsOperator
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite

/-! The left infinitesimal action on the coordinate algebra of a compact group. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open RationalComodule CompactHecke

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B)

/-- The left infinitesimal action as a derivation. -/
def rotation (D : AlgebraicGroupLieAlgebra ℂ B) : Derivation ℂ B B where
  toLinearMap := compactLeftDifferential D
  map_one_eq_zero' := by
    have e := compactLeftDifferential_mul hB D 1 1
    simpa only [one_mul,mul_one,left_eq_add] using e
  leibniz' f g := by
    change compactLeftDifferential D (f*g) =
      f * compactLeftDifferential D g + g * compactLeftDifferential D f
    rw [compactLeftDifferential_mul hB,mul_comm g,add_comm]

theorem integral_rotation (Λ : Module.Dual ℂ B) (hΛ : IsLeftIntegral (toConv Λ))
    (D : AlgebraicGroupLieAlgebra ℂ B) (f : B) :
    Λ (rotation hB D f) = 0 :=
  compactLeftDifferential_functional_zero Λ hΛ D f

theorem rotation_mem (W : TauCeti.Subcoalgebra ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) {f : B} (hf : f ∈ W) :
    rotation hB D f ∈ W :=
  (translate_on_summand (fun _ : Unit ↦ W) () (toConv (tangentFunctional B D)) f hf).1

/-- Each regular function lies in a finite-dimensional subcoalgebra.
The entire subcoalgebra is preserved by every left infinitesimal action. -/
theorem locally_finite_laplacian {ι : Type*} [Fintype ι]
    (D : ι → AlgebraicGroupLieAlgebra ℂ B) :
    LocallyFinite (laplacian fun i ↦ rotation hB (D i)) := by
  intro f
  obtain ⟨W,hW,hf⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem
    (k := ℂ) f
  refine ⟨W.toSubmodule,hf,hW,?_⟩
  intro g hg
  rw [laplacian_apply]
  apply W.toSubmodule.neg_mem
  exact W.toSubmodule.sum_mem fun i _ ↦
    rotation_mem hB W (D i) (rotation_mem hB W (D i) hg)

end ClassicalFPP.SphericalMoments
