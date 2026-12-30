import SharedGK.Modules.Basic
import AlgebraicFPP.InductionInStages
import AlgebraicFPP.Main
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.RealizedCompactOrbits

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open ClassicalLinearRealGroup
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

/-- The irreducibility or vanishing assertion in the strictly good range
on a connected compact group with real adjoint action. -/
def ClassicalGoodRange : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (P : CartanPair A g) (K : CompactRealization A), P.AdjointDefinedOverReal →
    (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
    GoodRangeSimple (P := P) K.linearlyReductive

/-- For a maximal compact subgroup, the compact realization and the
reality of the adjoint action follow from its defining properties. -/
theorem ClassicalGoodRange.of_group (h : ClassicalGoodRange)
    {H : ClassicalLinearRealGroup G} :
    letI := H.simple
    ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A]
      (P : CartanPair A 𝔤₀) (ha : H.HasCompactPair P),
      letI := P.complex_isKilling
      letI := HasCompactPair.finite_type (G := H) ha
      GoodRangeSimple (P := P) (HasCompactPair.reductive (G := H) ha) := by
  letI := H.simple
  intro A _ _ P ha
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) ha
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) ha
  intro B _ _ Q hb Z ξ
  exact h P K (HasCompactPair.adjoint_real (G := H) ha) hk Q hb Z ξ

end ClassicalFPP.ABPTV
