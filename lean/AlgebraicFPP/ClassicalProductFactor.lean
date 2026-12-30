import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedFiniteProduct
import AlgebraicFPP.LeftMain

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

namespace ABPTV
open ClassicalLinearRealGroup

/-- A classical linear factor, with its prescribed maximal compact subgroup
and choices of positive roots. The norm is the Killing norm up to scaling. -/
structure ClassicalFactor where
  G₀ : Type
  [ringG : CommRing G₀]
  [hopfG : HopfAlgebra ℝ G₀]
  [dimG : FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G₀)]
  G : ClassicalLinearRealGroup G₀
  A : Type
  [ringA : CommRing A]
  [hopfA : HopfAlgebra ℝ A]
  P : letI := G.simple
      CartanPair A (AlgebraicGroupLieAlgebra ℝ G₀)
  compact : letI := G.simple
            G.HasCompactPair P
  D : letI := G.simple
      CompactWeightData P
  norm : letI := G.simple
         D.HasKillingNorm
  C : letI := G.simple
      letI := P.complex_isKilling
      PositiveCartan (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G₀)

namespace ClassicalFactor

attribute [instance] ringG hopfG dimG ringA hopfA
variable (M : ClassicalFactor)

/-- The real compact group realizes the coordinate algebra, and the
complexification of its compact subgroup is connected. -/
theorem realization :
    ∃ K : CompactRealization M.A, SecondCountableTopology K.K ∧
      ∀ e : ℂ ⊗[ℝ] M.A, e * e = e → e = 0 ∨ e = 1 := by
  letI := M.G.simple
  letI := HasCompactPair.finite_type (G := M.G) M.compact
  obtain ⟨K,_,ht,hc⟩ := HasCompactPair.realization (G := M.G) M.compact
  exact ⟨K,ht,hc⟩

/-- The compact and full Cartan subalgebras are those of the given factor. -/
def factor : ProductFactor := by
  letI := M.G.simple
  letI := M.P.complex_isKilling
  letI := HasCompactPair.finite_type (G := M.G) M.compact
  exact { A := M.A, g := AlgebraicGroupLieAlgebra ℝ M.G₀
          P := M.P, D := M.D, C := M.C, K := M.realization.choose
          countable := M.realization.choose_spec.1
          adjoint := HasCompactPair.adjoint_real (G := M.G) M.compact }

theorem connected : M.factor.ConnectedCompact :=
  M.realization.choose_spec.2

/-- Specialization of the assertion for the original group at its
given compact subgroup. All structure maps on the module are unchanged. -/
theorem assertion (h : LeftTheorem11 M.G₀ M.G) :
    M.factor.D.HasKillingNorm ∧
    LeftFirstLevelAssertion M.factor.K.linearlyReductive M.factor.D M.factor.C := by
  letI := M.G.simple
  exact ⟨M.norm,h M.A M.P M.D M.C M.compact M.norm⟩

end ClassicalFactor
end ABPTV
end ClassicalFPP
