import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.CompactSections

variable {E H K U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (IK : ModelWithCorners ℝ E H)
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup IK ∞ K]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [Module.Finite ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [Module.Finite ℂ Y]
  (C : Subgroup K) (μ : Representation ℂ K U) (σ : Representation ℂ C Y)

/-- Evaluation is Frobenius reciprocity on the actual smooth compact-finite functions,
for every smooth finite-dimensional source and every finite-dimensional inducing fibre. -/
def smoothFrobenius
    (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ) :
    IntertwiningMap μ
        (smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype σ).toRepresentation
      ≃ₗ[ℂ] IntertwiningMap (μ.comp C.subtype) σ := by
  let W := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype σ
  let j : IntertwiningMap W.toRepresentation (coind C.subtype σ) :=
    ⟨W.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  let e := coinducedIntertwiningEquiv C.subtype μ σ
  let L := e.toLinearMap.comp (IntertwiningMap.llcomp μ W.toRepresentation (coind C.subtype σ) j)
  apply LinearEquiv.ofBijective L
  constructor
  · intro f g h
    have he : j.comp f = j.comp g := e.injective h
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact Subtype.ext (congrArg (fun T : IntertwiningMap μ (coind C.subtype σ) ↦ T v) he)
  · intro φ
    let T := e.symm φ
    have hmem (v : U) : T v ∈ W := by
      refine ⟨?_, T.range, ⟨v, rfl⟩, Module.Finite.range T.toLinearMap⟩
      exact contMDiff_linearMap_finite_orbit inferInstance μ hμ φ.toLinearMap v
    let t : IntertwiningMap μ W.toRepresentation :=
      ⟨T.toLinearMap.codRestrict W.toSubmodule hmem, fun k ↦ LinearMap.ext fun v ↦
        Subtype.ext (T.isIntertwining μ (coind C.subtype σ) k v)⟩
    refine ⟨t, ?_⟩
    change e (j.comp t) = φ
    exact e.apply_symm_apply φ

end ClassicalFPP.CompactSections
