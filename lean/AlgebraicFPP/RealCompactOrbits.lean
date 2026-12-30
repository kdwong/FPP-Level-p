import SharedGK.Modules.Basic
import AlgebraicFPP.RealCompactTangent
import AlgebraicFPP.CompactPointSurjection
import SharedGK.ParabolicPairs.InductionPairs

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

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

open ClassicalLinearRealGroup
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- The compact realization and the real adjoint action imply all the
orbit and tangent assertions used in comparing compact Cartans.
No ambient algebraic realization of the noncompact group is required. -/
theorem CartanPair.compact_orbits (P : CartanPair A g)
    (K : CompactRealization A) (hr : P.AdjointDefinedOverReal) :
    P.CompactOrbits := by
  letI := ambientPresentation P K.linearlyReductive
  refine ⟨P.pointAd_real_of_adjoint hr,?_,?_⟩
  · intro x l
    have h : Continuous (fun u : K.K ↦ (l (P.pointAd (K.point u) x)).re) := by
      simp only [P.pointAd_apply,complexPointHom_apply]
      exact Complex.continuous_re.comp
        (continuous_atPoint_coefficient P.adjoint (fun u ↦ complexPoint A (K.point u).ofConv)
          K.regular x l)
    obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
    refine ⟨K.point b,fun q ↦ ?_⟩
    obtain ⟨u,rfl⟩ := K.point_onto q
    exact hb (Set.mem_univ u)
  · intro X hX
    have hm : X.val ∈ P.inclusion.range := by
      rw [show P.inclusion.range = P.k from P.range_eq_fixed]
      exact X.property
    obtain ⟨D,hD⟩ := hm
    change P.inclusion D = X.val at hD
    obtain ⟨c,hc,hd⟩ := real_tangent_curve D
      (P.real_tangent_of_inclusion hr D (by rw [hD,hX]))
    refine ⟨fun t ↦ toConv (c t),congrArg toConv hc,fun x ↦ ?_⟩
    have he := atPoint_derivative P.adjoint (fun t ↦ complexPoint A (c t)) D hd x
    rw [P.adjoint_differential D x,hD] at he
    simp only [P.pointAd_apply,complexPointHom_apply]
    exact he

end ClassicalFPP
