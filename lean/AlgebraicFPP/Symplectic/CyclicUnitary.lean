import AlgebraicFPP.Symplectic.CyclicHC
import AlgebraicFPP.Symplectic.CyclicConnected
import ClassicalFPP.RationalCoinduction
import ClassicalFPP.RationalConnectedSesquilinearForm
import ClassicalFPP.RealPointHermitianAlgebraic

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CyclicSpace
open Oscillator RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀] {σ : Type} [Fintype σ]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial σ ℂ))
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "W" => LinearMap.range (orbit ρ 1)

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] (Q : CartanPair A₀ g₀)
  [R : Q.pairCoordinates.Presentation]
local notation "A" => ℂ ⊗[ℝ] A₀

local notation "δ" => CoordinateConjugation.complexification A₀

/-- The cyclic space of a polynomial representation is a simple
unitarizable algebraic Harish–Chandra module. The hypotheses specify
the adjoints on the real form, the rational character on the generating
line and the compact direction measuring total degree. -/
theorem unitary_of_character
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (hκ : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      complexificationConjugation g₀ (Q.inclusion D) = Q.inclusion ((δ).tangent D))
    (χ : GroupLike ℂ A)
    (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      ρ (Q.inclusion D) 1 = tangentFunctional A D (χ : A) • 1)
    (hskew : ∀ (x : g₀) p q, form (ρ (1 ⊗ₜ[ℝ] x) p) q = -form p (ρ (1 ⊗ₜ[ℝ] x) q))
    (D : AlgebraicGroupLieAlgebra ℂ A) (b : ℂ)
    (hz : ∀ p, ρ (Q.inclusion D) p = euler σ p + b • p) :
    ∃ X : HC.{0} R.pair, (ABPTV.inCoordinates (P := Q.pairCoordinates) R X).IsIrreducible ∧
      ABPTV.IsUnitarizable (P := Q) R X ∧ ∃ v : X.obj.V,
        v ≠ 0 ∧ ∀ x (z : ℂ), ρ x 1 = z • 1 → X.obj.lieAction x v = z • v := by
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective Q.inclusion.toLinearMap Q.injective_inclusion
  obtain ⟨c,hc⟩ := exists_compatible ρ 1 Q.pairCoordinates hA hconn
    Q.preservesBracket Q.adjoint_differential χ hv
  apply unitary_cyclic ρ Q hskew D b hz c hc
  let _ := c
  have hdiff (d : AlgebraicGroupLieAlgebra ℂ A) (v : W) :
      LinearMap.tensorComponent (tangentFunctional A d) (c.coact v) =
        action ρ 1 (Q.inclusion d) v :=
    LinearMap.congr_fun (hc.1 d).symm v
  intro k p q
  have ht := sesquilinear_invariant_of_connected (δ) hA hconn c (restrictedForm ρ)
    (by
      intro d u v
      rw [hdiff, hdiff, ← hκ]
      exact conjugate_adjoint ρ hskew (Q.inclusion d) u v)
    (WithConv.toConv (complexPoint A₀ k)) p q
  rw [complexificationConjugation_fixed_realPoint k] at ht
  exact ht

end ClassicalFPP.CyclicSpace
