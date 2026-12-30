import SharedGK.Modules.Basic
import AlgebraicFPP.PairedTensorTangent
import AlgebraicFPP.PairedCovector
import ClassicalFPP.DegreeZeroParabolicIdeals

/-! The differential of a motion on the paired axes vanishes on the
image of the adjoint of every diagonal split element. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SectionSix LieAlgebra RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n c : ℕ} {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "b₀" => pairedBasis n c
local notation "σ₀" => complexificationConjugation g₀
local notation "θ₀" => complexificationLieEquiv P.theta

variable (J : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
  (e : Fin c ↪ Fin n) (I : Finset (Fin c))

variable {K : Type} [Group K] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (Ω : SpinPairMap n c K)
  (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (j : IntertwiningMap (Ω.large.tprod Ω.small)
    (((pointRepresentation P.adjoint).comp κ).comp Ω.p))
  (hj : ∀ v, j v = (J v).val)

include hκ j hj

theorem pairedCovector_axis (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (i : Fin c) :
    pairedCovector J e I ⁅P.inclusion D,j ((b₀) (e i,i))⁆ = 0 := by
  rw [pairedCovector,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have ht := paired_tangent_zero (Ω := Ω) P.adjoint κ j (pairedRestriction J) hκ
    (fun v ↦ by rw [hj,pairedRestriction_left]) e m i D
  exact (congrArg (((b₀).coord (e m,m)).comp (pairedRestriction J))
    (P.adjoint_differential D (j ((b₀) (e i,i)))).symm).trans ht

theorem pairedCovector_bracket (y : Fin c → ℂ) (Y : ℂ ⊗[ℝ] g₀) :
    pairedCovector J e I ⁅j (pairedElement e y),Y⁆ = 0 := by
  have hy : Y ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨U,hU,V,hV,rfl⟩ := Submodule.mem_sup.mp hy
  have hw : j (pairedElement e y) ∈ P.p := by rw [hj]; exact (J _).property
  have hk : ⁅j (pairedElement e y),V⁆ ∈ P.k :=
    ProperThetaStableParabolic.lie_mem_compact_of_noncompact hw hV
  have hl : pairedCovector J e I ⁅j (pairedElement e y),V⁆ = 0 :=
    pairedCovector_compact J e I ⟨_,hk⟩
  have hadd : ⁅j (pairedElement e y), U + V⁆ =
      ⁅j (pairedElement e y), U⁆ + ⁅j (pairedElement e y), V⁆ :=
    (LieAlgebra.ad ℂ (𝔤) (j (pairedElement e y))).map_add U V
  rw [hadd, map_add, hl, add_zero, ← lie_skew, map_neg, neg_eq_zero]
  have hu : U ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact hU
  obtain ⟨D,hD⟩ := hu
  change P.inclusion D = U at hD
  rw [← hD,pairedElement,map_sum,lie_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := pairedCovector_axis J e I κ Ω hκ j hj D i
  rw [pairedBasis,Basis.tensorProduct_apply] at h
  rw [map_smul,lie_smul,map_smul,h,smul_zero]

end ClassicalFPP.SectionSeven.Axes
