import SharedGK.Modules.Basic
import AlgebraicFPP.CompactQuotientRealization
import AlgebraicFPP.RealCompactOrbits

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

namespace ABPTV.Inflation
variable (p : Inflation A B) (P : CartanPair A g)

theorem upstairs_pointAd (k : WithConv (B →ₐ[ℝ] ℝ)) (x : ℂ ⊗[ℝ] g) :
    (p.upstairs P).pointAd k x = P.pointAd (pointPullback p.pull k) x := by
  have hl : (complexPoint B k.ofConv).toLinearMap.comp p.pullℂ.toCoalgHom.toLinearMap =
      (complexPoint A ((pointPullback p.pull) k).ofConv).toLinearMap :=
    congrArg AlgHom.toLinearMap (p.complex_point_pull k)
  let _ := P.adjoint
  let _ := corestrictRationalComodule p.pullℂ.toCoalgHom P.adjoint
  have h := corestrict_coactComponent p.pullℂ.toCoalgHom P.adjoint
    (complexPoint B k.ofConv).toLinearMap x
  rw [hl] at h
  rw [CartanPair.pointAd_apply,CartanPair.pointAd_apply]
  exact h

/-- A finite central quotient preserves the compact conjugacy
argument with no further orbit hypothesis on the quotient. -/
theorem compact_orbits_downstairs [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
    (K : CompactRealization B)
    (hr : (p.upstairs P).AdjointDefinedOverReal) : P.CompactOrbits := by
  have h := (p.upstairs P).compact_orbits K hr
  refine ⟨?_,?_,?_⟩
  · intro k x
    obtain ⟨j,rfl⟩ := p.onto_real_points K k
    rw [← p.upstairs_pointAd,← p.upstairs_pointAd]
    exact h.real j x
  · intro x f
    obtain ⟨j,hj⟩ := h.maximum x f
    refine ⟨pointPullback p.pull j,fun k ↦ ?_⟩
    obtain ⟨i,rfl⟩ := p.onto_real_points K k
    rw [← p.upstairs_pointAd,← p.upstairs_pointAd]
    exact hj i
  · intro X hX
    obtain ⟨c,hc,hd⟩ := h.curves X hX
    refine ⟨fun t ↦ pointPullback p.pull (c t),by simp only [hc, map_one],fun x ↦ ?_⟩
    simp only [← p.upstairs_pointAd]
    exact hd x

end ABPTV.Inflation
end ClassicalFPP
