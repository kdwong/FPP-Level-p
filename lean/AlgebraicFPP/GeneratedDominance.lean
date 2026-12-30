import AlgebraicFPP.GeneratedSubgroupMap
import AlgebraicFPP.GeneratedTangentSpan
import AlgebraicFPP.ConnectedCoordinateDifferential

/-! Dominance on closed subgroups by comparison of compact tangent spaces. -/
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

variable {F J : Type} [CommRing F] [HopfAlgebra ℂ F] [CommRing J] [HopfAlgebra ℂ J]
  (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  (f : F →ₐc[ℂ] (ℂ ⊗[ℝ] A)) (r : F →ₐc[ℂ] J)

private theorem dominant_of_tangent_square {K : Type} [CommRing K] [HopfAlgebra ℂ K]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ J)]
    (hJ : AlgebraicPointsSeparate J) (hc : ∀ z : J, z*z = z → z = 0 ∨ z = 1)
    (hr : Function.Surjective r)
    (t : (ℂ ⊗[ℝ] A) →ₐc[ℂ] K) (a : J →ₐc[ℂ] K) (ha : a.comp r = t.comp f)
    (hu : ∀ E, ∃ D ∈ U, coordinateTangentMap f D = coordinateTangentMap r E)
    (hl : ∀ D ∈ U, ∃ Z, coordinateTangentMap t Z = D) :
    Function.Injective a := by
  apply injective_of_surjective_differential hJ hc a
  intro E
  obtain ⟨D,hD,he⟩ := hu E
  obtain ⟨Z,hZ⟩ := hl D hD
  refine ⟨Z,?_⟩
  have h : coordinateTangentMap r (coordinateTangentMap a Z) = coordinateTangentMap r E := by
    rw [← he,← hZ]
    change ((coordinateTangentMap r).comp (coordinateTangentMap a)) Z =
      ((coordinateTangentMap f).comp (coordinateTangentMap t)) Z
    rw [← coordinateTangentMap_comp,← coordinateTangentMap_comp,ha]
  apply tangentFunctional_injective
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y,rfl⟩ := hr x
  have heval := congrArg (fun w ↦ tangentFunctional F w y) h
  rw [coordinateTangentMap_functional r,coordinateTangentMap_functional r] at heval
  exact heval

/-- Suppose that a conjugation-stable subspace maps precisely onto
the tangent space of a connected closed subgroup. The subgroup it
generates maps dominantly to this closed subgroup. -/
theorem generated_dominant [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ J)]
    (hJ : AlgebraicPointsSeparate J)
    (hc : ∀ z : J, z*z = z → z = 0 ∨ z = 1)
    (hr : Function.Surjective r)
    (hs : ∀ X ∈ U, (CoordinateConjugation.complexification A).tangent X ∈ U)
    (ht : ∀ D ∈ U, ∃ E, coordinateTangentMap r E = coordinateTangentMap f D)
    (hu : ∀ E, ∃ D ∈ U, coordinateTangentMap f D = coordinateTangentMap r E) :
    let S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) := U
    ∃ a : J →ₐc[ℂ] (ℂ ⊗[ℝ] coordinate (A := A) S), Function.Injective a ∧
      a.comp r = (restrict (A := A) S).comp f := by
  let S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) := U
  obtain ⟨a,ha⟩ := generated_factors (A := A) S f r hr ht
  refine ⟨a,dominant_of_tangent_square U f r hJ hc hr (restrict (A := A) S) a ha hu ?_,ha⟩
  intro D hD
  exact generated_lift (A := A) U S (fun _ hx ↦ hx) D hD (hs D hD)

end ClassicalFPP.CompactFactor
