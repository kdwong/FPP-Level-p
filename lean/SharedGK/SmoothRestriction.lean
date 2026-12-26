import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules

/-! Compatibility on a compact real form.

These are the analytic identities used in differentiating group induction.
They require neither admissibility nor finite generation. -/

noncomputable section
open Representation
open scoped TensorProduct Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG G EK HK K V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : ENat.LEInfty (3 : ℕ∞ω)).out)
local instance : LieRing (GroupLieAlgebra IG G) := by infer_instance
local instance : LieAlgebra ℝ (GroupLieAlgebra IG G) := by infer_instance

/-- Smoothness of the restriction, covariance of the Lie action and agreement
of the real derivative on every smooth finite-dimensional invariant subspace. -/
structure SmoothCompactCompatibility [T2Space G] [T2Space K]
    [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EK]
    [CompleteSpace EK] [LieGroup IK ∞ K]
    (i : K →* G) (ρ : Representation ℂ K V)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop where
  smooth : ContMDiff IK IG ∞ i
  isSmoothLocallyFinite : IsSmoothLocallyFinite (I := IK) ρ
  covariance (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (v : V) :
    ρ k (σ X v) =
      σ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (mfderiv IG IG (fun g : G ↦ i k * g * (i k)⁻¹) 1).toLinearMap X) (ρ k v)
  differential (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule) :
    IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation →
      ∀ (v : S.toSubmodule) (X : GroupLieAlgebra IK K),
        S.toSubmodule.subtype (finiteOrbitDerivative (I := IK) hS S.toRepresentation v X) =
          σ (1 ⊗ₜ[ℝ] (mfderiv IK IG i 1 X)) (v : V)

end Langlands.RealCoveringGroups
