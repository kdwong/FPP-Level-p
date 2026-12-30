import SharedGK.Modules.Basic
import AlgebraicFPP.CompactCase
import AlgebraicFPP.CompactIdentityInvolution
import AlgebraicFPP.CompactSubgroup
import AlgebraicFPP.Main

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G B : Type} [CommRing G] [HopfAlgebra ℝ G]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G


/-- The compact case of Theorem 1.1. The compact pair used in the
statement may have any of the allowed algebraic presentations. -/
theorem theorem11_compact :
    letI := H.simple
    IsCartanInvolution (LieEquiv.refl : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔤₀) →
    (∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A]
      (P : CartanPair A 𝔤₀) (h : H.HasCompactPair P),
      letI := P.complex_isKilling
      letI := HasCompactPair.finite_type (G := H) h
      GoodRangeSimple (P := P) (HasCompactPair.reductive (G := H) h)) →
    Theorem11 G H := by
  letI := H.simple
  intro hid hgood A a hA P D
  letI := P.complex_isKilling
  intro C h hD
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  exact compact_firstLevel D (P.full_compact_of_identity hid)
    (HasCompactPair.reductive (G := H) h) C hD K
    (HasCompactPair.adjoint_real (G := H) h) hk (hgood P h)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
