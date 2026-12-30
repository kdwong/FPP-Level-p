import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionMixedPairing

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l a : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup a] [Module ℂ a]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- For a real radical trace, reality of both half-density terms
is automatic. -/
theorem inducingDifferentials_of_real_trace
    (N : NormalizedData P L) (S : SplitData N a) (Z : Representations.{u} L)
    (ν : Module.Dual ℂ a) (X : N.parabolicData.parabolic)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ v w, b (Z.action (N.parabolicData.projection X) v) w +
      b v (Z.action (N.parabolicData.projection X) w) = 0)
    (hν : conj (ν (S.projection X)) = ν (S.projection X))
    (r : ℝ)
    (htrace : LinearMap.trace ℂ N.parabolicData.radical.V
      (N.parabolicData.radical.action X) = (r : ℂ)) :
    let D (μ : Module.Dual ℂ a) (v : Z.V) :=
      Z.action (N.parabolicData.projection X) v +
        (N.halfDensity.differential X + (S.character μ).differential X) • v
    ∀ v w, b (D ν v) w + b v (D (-ν) w) =
      (r : ℂ) * b v w := by
  intro D v w
  have hδ : conj (N.halfDensity.differential X) = N.halfDensity.differential X := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [N.halfTrace, htrace, hhalf, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  exact (N.inducingDifferentials_mixed_trace S Z ν X b hskew hν hδ v w).trans
    (congrArg (fun y : ℂ ↦ y * b v w) htrace)

end ClassicalFPP.OrdinaryInduction.NormalizedData
