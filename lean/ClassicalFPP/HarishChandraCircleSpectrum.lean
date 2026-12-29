import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.Sl2PrimitiveSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.Sl2Spectrum

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

private local instance circleRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG EM HM G M V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  [Group M] [TopologicalSpace M] [ChartedSpace HM M] [LieGroup IM ∞ M]
  [CompactSpace M] [T2Space M] [AddCommGroup V] [Module ℂ V]

local notation "𝔤[" I "," A "]" => ℂ ⊗[ℝ] GroupLieAlgebra I A

/-- The compact differential is the prescribed original Harish–Chandra Lie action. -/
theorem harishChandra_compact_differential
    (i : M →* G) (σ : Representation ℂ M V)
    (d : 𝔤[IG,G] →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : SmoothCompactCompatibility (IG := IG) (IK := IM) i σ d)
    (X : GroupLieAlgebra IM M) :
    smoothLocallyFiniteDifferential H.isSmoothLocallyFinite X =
      d (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IG) i X) := by
  ext w
  obtain ⟨S, hw, hS, hs⟩ := H.isSmoothLocallyFinite w
  let v : S.toSubmodule := ⟨w, hw⟩
  change smoothLocallyFiniteDifferential H.isSmoothLocallyFinite X (v : V) = _
  rw [smoothLocallyFiniteDifferential_apply_of_mem H.isSmoothLocallyFinite S hS hs X v]
  exact H.differential S hS hs v X

/-- Multiplication by `i` gives the actual circle-weight operator on the unchanged fibre. -/
theorem harishChandra_imaginary_compact_differential
    (i : M →* G) (σ : Representation ℂ M V)
    (d : 𝔤[IG,G] →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : SmoothCompactCompatibility (IG := IG) (IK := IM) i σ d)
    (X : GroupLieAlgebra IM M) :
    Complex.I • smoothLocallyFiniteDifferential H.isSmoothLocallyFinite X =
      d (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IG) i X) := by
  rw [harishChandra_compact_differential IG IM i σ d H X]
  have ht : (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IG) i X) =
      Complex.I • (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IG) i X) :=
    TensorProduct.tmul_eq_smul_one_tmul Complex.I _
  rw [ht, map_smul]

variable [LieRingModule 𝔤[IG,G] V] [LieModule ℂ 𝔤[IG,G] V]

/-- Extremal generators prove the absolute spectrum bound for the actual compact differential. -/
theorem harishChandra_circle_abs_bound
    (i : M →* G) (σ : Representation ℂ M V)
    (H : SmoothCompactCompatibility (IG := IG) (IK := IM) i σ (LieModule.toEnd ℂ 𝔤[IG,G] V))
    (X : GroupLieAlgebra IM M) (e f : 𝔤[IG,G])
    (ht : IsSl2Triple
      (Complex.I ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IG) i X) e f)
    (k : ℝ)
    {ι : Type*} (v : ι → V)
    (hgen : LieSubmodule.lieSpan ℂ (ht.toLieSubalgebra ℂ) (Set.range v) = ⊤)
    (hv : ∀ j, ht.HasPrimitiveVectorWith (v j) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (v j) (-(k : ℂ)))
    (u : ℂ)
    (hu : (Complex.I • smoothLocallyFiniteDifferential H.isSmoothLocallyFinite X).HasEigenvalue u) :
    k ≤ |u.re| := by
  rw [harishChandra_imaginary_compact_differential IG IM i σ (LieModule.toEnd ℂ 𝔤[IG,G] V) H X] at hu
  exact abs_re_ge_of_sl2_subalgebra_generators ht k v hgen hv u hu

end ClassicalFPP.Sl2Spectrum
