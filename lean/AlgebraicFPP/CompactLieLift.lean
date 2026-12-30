import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedCompactCover
import AlgebraicFPP.CompactSubgroup
import AlgebraicFPP.ConnectedCentralQuotient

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

/-- A linear group is a quotient of an integrating compact cover. The
kernel, the tangent map and descent of functions are consequences. -/
theorem linear_central_quotient [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)] :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, ∀ h : H.HasCompactPair P,
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) h
    ∀ (Q : CartanPair B 𝔤₀) (L : CompactRealization B),
      Q.theta = P.theta → Q.AdjointDefinedOverReal →
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) →
      IntegratesFinite Q →
      ∃ p : Inflation A B, p.upstairs P = Q ∧
        SectionTen.CentralQuotient (p.compact
          (HasCompactPair.reductive (G := H) h) L.linearlyReductive P) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  intro Q L e hq hb hQ
  have hp := HasCompactPair.adjoint_real (G := H) h
  obtain ⟨K,_,_,ha⟩ := HasCompactPair.realization (G := H) h
  obtain ⟨p,hp'⟩ : ∃ p : Inflation A B, p.upstairs P = Q := by
    obtain ⟨r,hr,_,ht,_⟩ := h
    exact integrated_compact_cover P Q hQ e K L ha hb hp hq r hr.1 ht
  exact ⟨p,hp',p.central_quotient _ _ P L hb⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
