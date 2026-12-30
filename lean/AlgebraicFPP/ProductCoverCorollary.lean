import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalProductQuotient
import AlgebraicFPP.CompactCoverPoints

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

/-- Corollary 10.2 for a covering of real compact groups. In the
Lie algebra coordinates given by the differential, the Cartan
involutions agree and the action on the Lie algebra is equivariant.
No identification of induction functors is assumed. -/
theorem corollary102_of_real_cover (F : ClassicalFactor) (L : List ClassicalFactor)
    (h : ∀ N ∈ F :: L, LeftTheorem11 N.G₀ N.G)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] :
    let M := ProductFactor.finiteProduct F.factor (L.map ClassicalFactor.factor)
    ∀ (P : CartanPair A M.g) (K : CompactRealization A)
      (f : A →ₐc[ℝ] M.A),
      (∀ k : A →ₐ[ℝ] ℝ, ∃ t : M.A →ₐ[ℝ] ℝ, t.comp f.toAlgHom = k) →
      M.P.theta = P.theta → Inflation.PreservesAdjoint P M.P f →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g),
        LeftFirstLevelAssertion K.linearlyReductive D C := by
  intro M P K f hs hθ ha
  obtain ⟨p,_,hp⟩ := Inflation.of_real_points P M.P M.K f
    (Inflation.injective_of_onto K f hs) hθ ha
  exact corollary102_of_theorem11 F L h P p hp

end ABPTV
end ClassicalFPP
