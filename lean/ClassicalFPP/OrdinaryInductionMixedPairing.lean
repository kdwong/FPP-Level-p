import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.OrdinaryInductionEvaluation

/-! The mixed trace identity in the inducing fibre of ordinary induction. -/

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u

variable {A B g l a : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup a] [Module ℂ a]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- The two ordinary inducing differentials at opposite real parameters
are adjoint up to the modular trace. The trace is the adjoint trace on
the radical of the projection to the inducing Levi. -/
theorem inducingDifferentials_mixed_trace
    (N : NormalizedData P L) (S : SplitData N a) (Z : Representations.{u} L)
    (ν : Module.Dual ℂ a) (X : N.parabolicData.parabolic)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ v w, b (Z.action (N.parabolicData.projection X) v) w +
      b v (Z.action (N.parabolicData.projection X) w) = 0)
    (hν : conj (ν (S.projection X)) = ν (S.projection X))
    (hδ : conj (N.halfDensity.differential X) = N.halfDensity.differential X) :
    let D (μ : Module.Dual ℂ a) (v : Z.V) :=
      Z.action (N.parabolicData.projection X) v +
        (N.halfDensity.differential X + (S.character μ).differential X) • v
    ∀ v w, b (D ν v) w + b v (D (-ν) w) =
      LinearMap.trace ℂ N.parabolicData.radical.V (N.parabolicData.radical.action X) *
        b v w := by
  intro D v w
  dsimp only [D]
  simp only [S.differential, LinearMap.neg_apply, map_add, map_smulₛₗ,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hδ, hν,
    map_add (b v), map_smul (b v)]
  calc
    _ = (b (Z.action (N.parabolicData.projection X) v) w +
        b v (Z.action (N.parabolicData.projection X) w)) +
        (2 * N.halfDensity.differential X) * b v w := by ring
    _ = _ := by rw [hskew, zero_add, N.halfTrace]; ring

/-- Evaluation at the identity gives the mixed trace identity for the
two actual ordinary induced modules at opposite real parameters. -/
theorem parameterEvaluation_mixed_trace
    (N : NormalizedData P L) (S : SplitData N a) (Z : Representations.{u} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (ν : Module.Dual ℂ a) (X : N.parabolicData.parabolic)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ v w, b (Z.action (N.parabolicData.projection X) v) w +
      b v (Z.action (N.parabolicData.projection X) w) = 0)
    (hν : conj (ν (S.projection X)) = ν (S.projection X))
    (hδ : conj (N.halfDensity.differential X) = N.halfDensity.differential X) :
    let I (μ : Module.Dual ℂ a) := (N.parameterFunctor (S.character μ) hP).obj Z
    let ε (μ : Module.Dual ℂ a) := N.parameterEvaluation hP (S.character μ) Z
    ∀ (v : (I ν).V) (w : (I (-ν)).V),
      b (ε ν ((I ν).action X.val v)) (ε (-ν) w) +
        b (ε ν v) (ε (-ν) ((I (-ν)).action X.val w)) =
        LinearMap.trace ℂ N.parabolicData.radical.V (N.parabolicData.radical.action X) *
          b (ε ν v) (ε (-ν) w) := by
  intro I ε v w
  dsimp only [I, ε]
  rw [N.parameterEvaluation_action, N.parameterEvaluation_action]
  exact N.inducingDifferentials_mixed_trace S Z ν X b hskew hν hδ _ _

end ClassicalFPP.OrdinaryInduction.NormalizedData
