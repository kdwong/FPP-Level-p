import SharedGK.Modules.Basic
import AlgebraicFPP.CompactAdjointOrbit
import AlgebraicFPP.CartanInclusionReal
import AlgebraicFPP.AdjointReal
import AlgebraicFPP.CompactPointSurjection

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2600

open ABPTV ClassicalLinearRealGroup Langlands.LinearAlgebraicGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair K g)
local notation "γ" => CoordinateConjugation.complexification K
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] K)

/-- The compact orbit properties only require a compact separating
family of real points and a real adjoint action. -/
theorem CartanPair.orbits_of_realization (C : CompactRealization K)
    (hr : P.AdjointDefinedOverReal) : P.CompactOrbits := by
  refine ⟨?_,?_,?_⟩
  · intro k x
    obtain ⟨u,rfl⟩ := C.point_onto k
    rw [P.pointAd_apply,P.pointAd_apply]
    exact ((C.adjoint_real_iff (P := P)).mp hr u x).symm
  · intro x l
    have hc : Continuous (fun u : C.K ↦ (l (P.pointAd (C.point u) x)).re) := by
      simp only [P.pointAd_apply,complexPointHom_apply]
      exact Complex.continuous_re.comp
        (continuous_atPoint_coefficient P.adjoint (fun u ↦ complexPoint K (C.point u).ofConv)
          C.regular x l)
    obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    refine ⟨C.point b,fun q ↦ ?_⟩
    obtain ⟨u,rfl⟩ := C.point_onto q
    exact hb (Set.mem_univ u)
  · intro X hX
    have hi : X.val ∈ P.inclusion.range := by
      rw [show P.inclusion.range = P.k from P.range_eq_fixed]
      exact X.property
    obtain ⟨D,hD⟩ := hi
    change P.inclusion D = X.val at hD
    have hδ : (γ).tangent D = D := by
      apply P.injective_inclusion
      rw [← InvariantDifferentials.inclusion_real P hr]
      exact (congrArg (σ) hD).trans (hX.trans hD.symm)
    have hl : ∀ a : K, ∃ y : ℝ,
        tangentFunctional (ℂ ⊗[ℝ] K) D (1 ⊗ₜ[ℝ] a) = (y : ℂ) := by
      intro a
      apply Complex.conj_eq_iff_real.mp
      have hf := (γ).functional_tangent D
      rw [hδ] at hf
      have hv := LinearMap.congr_fun hf (1 ⊗ₜ[ℝ] a)
      change conj (tangentFunctional (ℂ ⊗[ℝ] K) D
        ((γ).equiv (1 ⊗ₜ[ℝ] a))) = _ at hv
      rw [CoordinateConjugation.complexification_tmul,map_one] at hv
      exact hv
    obtain ⟨c,hc,hd⟩ := real_tangent_curve D hl
    refine ⟨fun t ↦ toConv (c t), congrArg toConv hc, fun x ↦ ?_⟩
    have he := atPoint_derivative P.adjoint (fun t ↦ complexPoint K (c t)) D hd x
    rw [P.adjoint_differential D x,hD] at he
    simp only [P.pointAd_apply,complexPointHom_apply]
    exact he

end ClassicalFPP
