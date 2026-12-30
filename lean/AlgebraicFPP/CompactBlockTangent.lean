import AlgebraicFPP.GradedOrthogonalBlock
import AlgebraicFPP.OrthogonalSubgroupSupport
import AlgebraicFPP.GeneratedTangentSpan
import ClassicalFPP.PairHermitianDual

/-! The tangent range of the compact group of a grading summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℂ g]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (s : Set J) (H : g)
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
local notation "U₀" => (directions φ s H P : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
local notation "δ" => CoordinateConjugation.complexification A

theorem lift_block (γ : PairConjugation P)
    (hγ : γ.coordinate = (δ)) (hr : ∀ X ∈ block φ s H, γ.lie X ∈ block φ s H)
    {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)} (hD : D ∈ directions φ s H P) :
    ∃ E, coordinateTangentMap (restrict (U₀)) E = D := by
  apply generated_lift (directions φ s H P).toSubmodule (U₀) (fun _ h ↦ h) D hD
  change P.inclusion ((δ).tangent D) ∈ block φ s H
  rw [← hγ,← γ.inclusion]
  exact hr _ hD

theorem tangent_centralizes (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate (U₀))) :
    ⁅P.inclusion (coordinateTangentMap (restrict (U₀)) E),H⁆ = 0 := by
  letI := P.adjoint
  rw [← R.adjoint_differential]
  refine tangent_fixed (U₀) P.adjoint H ?_ E
  intro D hD
  change TauCeti.Comodule.coactComponent (tangentFunctional (B) D) H = 0
  rw [R.adjoint_differential]
  exact hD.2

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (ho : Function.Involutive o) (hc : 2 < Fintype.card J)
  (hs : ∀ i, o i ∈ s ↔ i ∈ s)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (hk : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1)

include ho hc hs hA hr hk in
theorem tangent_mem_block (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate (U₀))) :
    coordinateTangentMap (restrict (U₀)) E ∈ directions φ s H P :=
  ⟨tangent_supported o ho hc P φ hA hr hk s hs (U₀) (fun _ h ↦ h.1) E,
    tangent_centralizes φ s H P E⟩

include ho hc hs hA hr hk in
/-- The compact group of a real orthogonal summand has precisely
the prescribed compact Lie algebra. -/
theorem tangent_range_block (γ : PairConjugation P)
    (hγ : γ.coordinate = (δ)) (hreal : ∀ X ∈ block φ s H, γ.lie X ∈ block φ s H) :
    (coordinateTangentMap (restrict (U₀))).range = directions φ s H P := by
  ext D
  constructor
  · rintro ⟨E,rfl⟩
    exact tangent_mem_block φ s H P ho hc hs hA hr hk E
  exact lift_block φ s H P γ hγ hreal

end ClassicalFPP.CompactFactor
