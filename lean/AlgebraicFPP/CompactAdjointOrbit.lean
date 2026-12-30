import AlgebraicFPP.CompactPointAdjoint
import AlgebraicFPP.RealTangentCurve
import AlgebraicFPP.CompactSubgroup

/-! The adjoint orbits of the real compact group are compact. Their
tangent vectors are the brackets with elements of the compact real form. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
namespace ClassicalFPP
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2600


namespace ClassicalLinearRealGroup
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A
local notation "𝔤" => ℂ ⊗[ℝ] 𝔤₀
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "σ" => complexificationConjugation 𝔤₀
variable [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] {G : ClassicalLinearRealGroup A}

theorem HasCompactPair.orbits :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P → P.CompactOrbits := by
  letI := G.simple
  intro P h
  have curves := HasCompactPair.curve (G := G) h
  obtain ⟨r,hr,hk,_,ha⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro k x
    apply differential_ext
    intro a
    rw [differential_conjugate,P.pointAd_apply,P.pointAd_apply,complexPointHom_apply]
    exact (congrArg (starRingEnd ℂ) (ha k.ofConv x a)).trans
      ((differential_conjugate _ x).symm.trans (ha k.ofConv (σ x) a).symm)
  · intro x l
    let C := hk.realization hr.1 hr.separating
    have hs : Function.Surjective C.point :=
      (Spec.mapMulEquiv (R := ℝ) (S := K) (T := ℝ)).symm.surjective
    have hc : Continuous (fun u : C.K ↦ (l (P.pointAd (C.point u) x)).re) := by
      simp only [P.pointAd_apply,complexPointHom_apply]
      exact Complex.continuous_re.comp
        (continuous_atPoint_coefficient P.adjoint (fun u ↦ complexPoint K (C.point u).ofConv)
          C.regular x l)
    obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    refine ⟨C.point b,fun q ↦ ?_⟩
    obtain ⟨u,rfl⟩ := hs q
    exact hb (Set.mem_univ u)
  · intro X hX
    have hi : X.val ∈ P.inclusion.range := by
      rw [show P.inclusion.range = P.k from P.range_eq_fixed]
      exact X.property
    obtain ⟨D,hD⟩ := hi
    change P.inclusion D = X.val at hD
    obtain ⟨c,hc,hd⟩ := curves D (by rw [hD,hX])
    refine ⟨fun t ↦ toConv (c t), congrArg toConv hc, fun x ↦ ?_⟩
    have he := atPoint_derivative P.adjoint (fun t ↦ complexPoint K (c t)) D hd x
    rw [P.adjoint_differential D x,hD] at he
    simp only [P.pointAd_apply,complexPointHom_apply]
    exact he

end ClassicalLinearRealGroup
end ClassicalFPP
