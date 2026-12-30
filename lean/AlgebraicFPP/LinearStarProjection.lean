import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import AlgebraicFPP.StarDefiningProjection
import AlgebraicFPP.StarLinearTorus
import AlgebraicFPP.CompactSubgroup
import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.SectionEightPolarizedWeightData

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionEight
variable {n : ℕ} [Nontrivial (Fin n)]


/-- On the maximal linear form of the quaternionic orthogonal group,
the defining compact projection follows from the Lie algebra coordinates. -/
theorem linear_star_projection :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    IntegratesFinite P → ∀ M : RealMatrixCoordinates P n,
      Nonempty (DefiningProjection P M.phi) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  intro hi M
  obtain ⟨K,_,_,hK⟩ := HasCompactPair.realization (G := H) h
  letI := ambientPresentation P K.linearlyReductive
  obtain ⟨D,C,hD,hφ⟩ := M.polarized.weight_data K.algebraicPoints hK
  change C.phi = M.phi at hφ
  obtain ⟨T⟩ := star_linear_torus (H := H) h C
  rw [← hφ]
  exact C.exists_defining_projection K.algebraicPoints hK K.linearlyReductive hD T hi

end InvariantDifferentials
end ABPTV
end ClassicalFPP
