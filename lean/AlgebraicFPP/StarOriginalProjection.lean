import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightPolarizedWeightData
import AlgebraicFPP.StarMatrixCover
import AlgebraicFPP.StarLinearTorus
import AlgebraicFPP.InflatedRealAdjoint
import AlgebraicFPP.ConnectedCentralQuotient
import AlgebraicFPP.StarRealTransport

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

/-- A connected linear real form of the quaternionic orthogonal Lie algebra
has a connected covering of its compact group carrying the defining
representation. The covering induces an isomorphism on compact tangent
algebras and the adjoint representation remains defined over the reals. -/
theorem exists_star_projection :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ M : RealMatrixCoordinates P n,
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A'),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      (p.upstairs P).AdjointDefinedOverReal ∧ Nonempty (DefiningProjection (p.upstairs P) M.phi) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro M
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  have hr := HasCompactPair.adjoint_real (G := H) h
  letI := ambientPresentation P K.linearlyReductive
  obtain ⟨D,C,hD,hφ⟩ := M.polarized.weight_data K.algebraicPoints hk
  change C.phi = M.phi at hφ
  obtain ⟨T⟩ := star_spin_torus (H := H) h C
  obtain ⟨L,r,a,t,K',p,hk',hq⟩ := C.matrix_cover K hk hr M hφ hD T
  rw [hφ] at hq
  exact ⟨L,r,a,t,K',p,hk',p.real_adjoint K K' hr,hq⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
