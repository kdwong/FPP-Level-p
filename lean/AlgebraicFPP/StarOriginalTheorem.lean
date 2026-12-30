import SharedGK.Modules.Basic
import AlgebraicFPP.StarOriginalProjection
import AlgebraicFPP.StarClassifiedDetection
import AlgebraicFPP.UnitarySummandInputs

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

variable {h : Type} [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]

/-- Theorem 1.1 in the quaternionic orthogonal case, from the good-range
irreducibility theorem of §2 and the unitary classification of §3.
Only the real Lie algebra is identified with the prescribed matrix form. -/
theorem theorem11_star (e : 𝔤₀ ≃ₗ⁅ℝ⁆ h) (Q : CartanPair B h)
    (M : RealMatrixCoordinates Q n)
    (hgood :
      letI := H.simple
      ∀ [IsKilling ℂ (ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G))]
        {A' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
        (P : CartanPair A' 𝔤₀) (K : CompactRealization A'), P.AdjointDefinedOverReal →
        (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) →
          GoodRangeSimple (P := P) K.linearlyReductive)
    (hu : UnitarySummandInputs) : Theorem11 G H := by
  letI := H.simple
  intro A₀ r a P W
  letI := P.complex_isKilling
  intro C hP hW
  letI := HasCompactPair.finite_type (G := H) hP
  obtain ⟨N⟩ := RealMatrixCoordinates.exists_of_real_equiv (P := P) e M
  obtain ⟨A',r',a',t',K',p,hk',hr',⟨q⟩⟩ := exists_star_projection (H := H) hP N
  obtain ⟨D,_,hD,_,hfirst⟩ := star_firstLevel_of_summands K' C
    (N.onCover p) q hk' hr' (hgood (p.upstairs P) K' hr' hk') hu
  exact p.firstLevel_connected (HasCompactPair.reductive (G := H) hP)
    K'.linearlyReductive K' hk' hD hfirst (HasCompactPair.orbits (G := H) hP) W hW C

end InvariantDifferentials
end ABPTV
end ClassicalFPP
