import SharedGK.RationalRepresentations.RealPoints
import SharedGK.Modules.LiePullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LieGroups.HomomorphismLieAlgebra

/-! Pullback of the compact differential through a smooth automorphism
fixing the compact group pointwise. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance automorphismRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E F G K V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "Iₘ" => 𝓘(ℝ, E)
local notation "Iₖ" => 𝓘(ℝ, F)

/-- Pullback through an automorphism fixing the compact factor preserves
covariance and the differential on every finite-dimensional invariant subspace. -/
theorem smoothCompactCompatibility_comp_automorphism
    (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : SmoothCompactCompatibility (IG := Iₘ) (IK := Iₖ) i ρ σ)
    (θ : MulAut G) (hθ : ContMDiff Iₘ Iₘ ∞ θ)
    (hθi : ContMDiff Iₘ Iₘ ∞ θ.symm) (hfix : θ.toMonoidHom.comp i = i) :
    SmoothCompactCompatibility (IG := Iₘ) (IK := Iₖ) i ρ
      (σ.comp (complexificationLieEquiv
        (LieGroups.equivLieEquiv θ hθ hθi)).toLieHom) := by
  let dθ := LieGroups.homLieDifferential (I := Iₘ) (J := Iₘ) θ.toMonoidHom
  let Dθ := complexificationLieEquiv (LieGroups.equivLieEquiv θ hθ hθi)
  have hcompact (X : GroupLieAlgebra Iₖ K) :
      dθ (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) i X) =
        LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) i X := by
    have hd := LieGroups.homLieDifferential_comp i θ.toMonoidHom h.smooth hθ
    rw [hfix] at hd
    exact (DFunLike.congr_fun hd X).symm
  refine ⟨h.smooth, h.isSmoothLocallyFinite, ?_, ?_⟩
  · intro k Z v
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [map_add, LinearMap.add_apply, hZ, hZ']
    | tmul z X =>
      change ρ k (σ (z ⊗ₜ[ℝ] dθ X) v) =
        σ (z ⊗ₜ[ℝ] dθ (LieGroups.lieAdjoint (I := Iₘ) (i k) X)) (ρ k v)
      have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hθ (i k) X
      have hk : θ.toMonoidHom (i k) = i k := DFunLike.congr_fun hfix k
      rw [hk] at hd
      change dθ (LieGroups.lieAdjoint (I := Iₘ) (i k) X) =
        LieGroups.lieAdjoint (I := Iₘ) (i k) (dθ X) at hd
      rw [hd]
      exact h.covariance k (z ⊗ₜ[ℝ] dθ X) v
  · intro S hS hs v X
    change S.toSubmodule.subtype (finiteOrbitDerivative (I := Iₖ) hS S.toRepresentation v X) =
      σ (1 ⊗ₜ[ℝ] dθ (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) i X)) v.val
    rw [hcompact]
    exact h.differential S hS hs v X

/-- Pullback along a smooth automorphism fixing the real compact group
preserves the given algebraic compact action. -/
theorem isHarishChandraModule_comp_automorphism
    {i : K →* G} (A : ComplexifiedPair (IC := Iₖ) (IG := Iₘ) i)
    (π : Representation ℂ A.K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ G) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : IsHarishChandraModule A.pair π σ)
    (θ : MulAut G) (hθ : ContMDiff Iₘ Iₘ ∞ θ)
    (hθi : ContMDiff Iₘ Iₘ ∞ θ.symm) (hfix : θ.toMonoidHom.comp i = i) :
    IsHarishChandraModule A.pair π
      (σ.comp (complexificationLieEquiv
        (LieGroups.equivLieEquiv θ hθ hθi)).toLieHom) :=
  ⟨(A.isGKModule_iff_smoothCompatibility h.1.1).mpr
     (smoothCompactCompatibility_comp_automorphism i _ σ
       (A.smoothCompatibility h.1) θ hθ hθi hfix),
   h.2.1, isFinitelyGeneratedLieAction_comp_lieEquiv σ _ h.2.2⟩

end ClassicalFPP
