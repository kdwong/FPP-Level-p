import ClassicalFPP.SectionFourPlaneMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential

/-! Multiplicity for the original compact-group intertwiners, obtained by
differentiating their equivariance and using the reflection relation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

private local instance compactMultiplicityReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance compactMultiplicityTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H C U D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

def planeGroupActionEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ C V) (r : C) : V ≃ₗ[ℂ] V :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V (ρ.asGroupHom r)

@[simp] theorem planeGroupActionEquiv_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ C V) (r : C) (v : V) : planeGroupActionEquiv ρ r v = ρ r v := rfl

theorem plane_compactIntertwiner_cartan
    (τ : Representation ℂ C U) (ρ : Representation ℂ C D)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (Z : GroupLieAlgebra I C)
    (hH : ∀ u, ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance τ hτ Z u)
    (hh : ∀ d, ⁅planeH, d⁆ = -Complex.I • smoothLocallyFiniteDifferential hρ Z d)
    (f : τ.IntertwiningMap ρ) : IsPlaneCartanEvaluation f.toLinearMap := by
  intro u
  rw [hH, map_smul]
  have hn : f.toLinearMap (finiteRepresentationDifferential inferInstance τ hτ Z u) =
      smoothLocallyFiniteDifferential hρ Z (f.toLinearMap u) :=
    smoothLocallyFiniteDifferential_natural_of_finite inferInstance hτ hρ f Z u
  rw [hn, hh, smul_smul]
  congr 1
  ring

theorem plane_group_reflection_reverses_cartan
    (τ : Representation ℂ C U)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (Z : GroupLieAlgebra I C)
    (hH : ∀ u, ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance τ hτ Z u)
    (r : C) (hr : LieGroups.lieAdjoint (I := I) r Z = -Z) :
    ∀ u, planeGroupActionEquiv τ r ⁅cartanH, u⁆ =
      -⁅cartanH, planeGroupActionEquiv τ r u⁆ := by
  let p := (MulAut.conj r).toMonoidHom
  have hp : ContMDiff I I ∞ p := LieGroups.contMDiff_conjugation (I := I) r
  have hτp : IsSmoothFiniteRepresentation (I := I) inferInstance (τ.comp p) := hτ.comp p hp
  have he (c : C) (u : U) : (τ r) (τ c u) = (τ.comp p) c ((τ r) u) := by
    change τ r (τ c u) = τ (r * c * r⁻¹) (τ r u)
    simp only [← Module.End.mul_apply, ← map_mul]
    simp [mul_assoc]
  intro u
  have hd := finiteRepresentationDifferential_natural_of_intertwining
    inferInstance inferInstance (τ.comp p) τ hτp hτ (τ r) he Z u
  rw [finiteRepresentationDifferential_comp_hom I I inferInstance τ hτ p hp Z] at hd
  change τ r (finiteRepresentationDifferential inferInstance τ hτ Z u) =
    finiteRepresentationDifferential inferInstance τ hτ (LieGroups.lieAdjoint (I := I) r Z)
      (τ r u) at hd
  rw [hr, map_neg, LinearMap.neg_apply] at hd
  simp only [planeGroupActionEquiv_apply, hH, map_smul, hd, smul_neg]

theorem plane_compactIntertwiner_joint
    (τ : Representation ℂ C U) (ρ : Representation ℂ C D)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (Z : GroupLieAlgebra I C)
    (hH : ∀ u, ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance τ hτ Z u)
    (hh : ∀ d, ⁅planeH, d⁆ = -Complex.I • smoothLocallyFiniteDifferential hρ Z d)
    (r : C) (f : τ.IntertwiningMap ρ) :
    f.toLinearMap ∈ planeJointIntertwiners (planeGroupActionEquiv τ r) (planeGroupActionEquiv ρ r) := by
  refine ⟨plane_compactIntertwiner_cartan τ ρ hτ hρ Z hH hh f, ?_⟩
  intro u
  exact f.isIntertwining τ ρ r u

variable [LieModule.IsIrreducible ℂ compactLie U]

/-- The full compact-group intertwining space is spanned by any of its
nonzero elements; no multiplicity assertion is assumed. -/
theorem plane_compactIntertwiner_scalar
    (τ : Representation ℂ C U) (ρ : Representation ℂ C D)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (Z : GroupLieAlgebra I C)
    (hH : ∀ u, ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance τ hτ Z u)
    (hh : ∀ d, ⁅planeH, d⁆ = -Complex.I • smoothLocallyFiniteDifferential hρ Z d)
    (r : C) (hr : LieGroups.lieAdjoint (I := I) r Z = -Z)
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (ψ : τ.IntertwiningMap ρ) (hψ : ψ ≠ 0) (f : τ.IntertwiningMap ρ) :
    ∃ c : ℂ, f = c • ψ := by
  have hR := plane_group_reflection_reverses_cartan τ hτ Z hH r hr
  have hjψ := plane_compactIntertwiner_joint τ ρ hτ hρ Z hH hh r ψ
  have hjf := plane_compactIntertwiner_joint τ ρ hτ hρ Z hH hh r f
  have hψ0 : ψ ⁅loweringF, v⁆ ≠ 0 := by
    intro hz
    apply hψ
    apply Representation.IntertwiningMap.ext
    exact jointTargetMap_zero_of_positive_zero ψ.toLinearMap hjψ.1
      (planeGroupActionEquiv τ r) (planeGroupActionEquiv ρ r) hR hjψ.2
      k v P vp vm Pp Pm hgen hz
  obtain ⟨c, hc⟩ := jointTargetMap_scalar (planeGroupActionEquiv τ r) (planeGroupActionEquiv ρ r)
    hR k hk v P vp vm Pp Pm hgen ψ.toLinearMap hjψ hψ0 f.toLinearMap hjf
  exact ⟨c, Representation.IntertwiningMap.ext hc⟩

theorem plane_compactIntertwiner_finrank_one
    (τ : Representation ℂ C U) (ρ : Representation ℂ C D)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (Z : GroupLieAlgebra I C)
    (hH : ∀ u, ⁅cartanH, u⁆ = (-2 * Complex.I) •
      finiteRepresentationDifferential inferInstance τ hτ Z u)
    (hh : ∀ d, ⁅planeH, d⁆ = -Complex.I • smoothLocallyFiniteDifferential hρ Z d)
    (r : C) (hr : LieGroups.lieAdjoint (I := I) r Z = -Z)
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (ψ : τ.IntertwiningMap ρ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ (τ.IntertwiningMap ρ) = 1 := by
  have hs : (⊤ : Submodule ℂ (τ.IntertwiningMap ρ)) = Submodule.span ℂ {ψ} := by
    apply le_antisymm
    · intro f _
      obtain ⟨c, rfl⟩ := plane_compactIntertwiner_scalar τ ρ hτ hρ Z hH hh r hr
        k hk v P vp vm Pp Pm hgen ψ hψ f
      exact (Submodule.span ℂ {ψ}).smul_mem c (Submodule.mem_span_singleton_self ψ)
    · exact le_top
  have he := congrArg (fun N : Submodule ℂ (τ.IntertwiningMap ρ) ↦ Module.finrank ℂ N) hs
  simpa only [finrank_top, finrank_span_singleton hψ] using he

end ClassicalFPP.SectionFour.RealPlane
